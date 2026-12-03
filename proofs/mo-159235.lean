import OMAStatements.S_mo_159235
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Data.List.Chain
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_159235

namespace OMA.S_mo_159235

private theorem suffix_exists {G : Type*} [Group G] [Finite G] (T : Set G)
    (w : List G) (hw : ∀ a ∈ w, a ∈ T) :
    ∃ v : List G, (∀ a ∈ v, a ∈ T) ∧ v.prod = w.prod⁻¹ := by
  induction w with
  | nil => exact ⟨[], by simp⟩
  | cons a w ih =>
    obtain ⟨v, hv, hp⟩ := ih fun b hb => hw b (List.mem_cons_of_mem a hb)
    let := Fintype.ofFinite G
    let k := Fintype.card G - 1
    have hcard : 0 < Fintype.card G := Fintype.card_pos
    have he : a ^ k = a⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel hcard, pow_card_eq_one]
    refine ⟨v ++ List.replicate k a, ?_, ?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hv b hb
      · rw [List.eq_of_mem_replicate hb]
        exact hw a (by simp)
    · simp [hp, he, List.prod_replicate]

private theorem cyclic_of_letters {G : Type*} [Group G] {T : Set G}
    (hT : ∀ a ∈ T, ∀ b ∈ T, a * b ≠ 1) {w : List G}
    (hw : ∀ a ∈ w, a ∈ T) :
    (w ++ w.take 1).IsChain (fun a b => a * b ≠ 1) := by
  have hsub : ∀ c ∈ w ++ w.take 1, c ∈ T := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hw c h
    · exact hw c (List.mem_of_mem_take h)
  apply List.Pairwise.isChain
  exact List.pairwise_of_forall_mem_list fun a ha b hb => hT a (hsub a ha) b (hsub b hb)

private theorem finiteRootedWalk {G : Type*} [Group G] [Finite G] (S : Set G) (n : ℕ) :
    Finite (RootedWalk S n) := by
  apply Finite.of_injective (f := fun w : RootedWalk S n =>
    (w.1, fun i : Fin n => w.2.1[i.val]'(by rw [w.2.2.1]; exact i.isLt)))
  rintro ⟨a, u, hu⟩ ⟨b, v, hv⟩ h
  have hlen : u.length = v.length := hu.1.trans hv.1.symm
  have hword : u = v := List.ext_getElem hlen fun i hiu hiv =>
    congrFun (congrArg Prod.snd h) ⟨i, by simpa only [← hu.1] using hiu⟩
  have hfirst : a = b := congrArg (Prod.fst : G × (Fin n → G) → G) h
  exact Prod.ext hfirst (Subtype.ext hword)

/-- Complete each word using a suffix chosen for its product. The suffix lengths have a
uniform bound because the group is finite, and the original word is recovered by taking
the prefix of its prescribed length. -/
private theorem count_walks {G : Type*} [Group G] [Finite G] (S : Set G) {t : ℕ}
    (letter : Fin t ↪ G) (hS : ∀ i, letter i ∈ S)
    (hT : ∀ i j, letter i * letter j ≠ 1) :
    ∃ B : ℕ, ∀ n : ℕ, t ^ n ≤
      ∑ k : Fin (B + 1), Nat.card (RootedWalk S (n + k.val)) := by
  classical
  let T : Set G := Set.range letter
  let Reachable := { g : G // ∃ w : List G, (∀ a ∈ w, a ∈ T) ∧ w.prod = g }
  let := Fintype.ofFinite Reachable
  have hsuffix (g : Reachable) :
      ∃ v : List G, (∀ a ∈ v, a ∈ T) ∧ v.prod = g.val⁻¹ := by
    obtain ⟨w, hw, hprod⟩ := g.property
    simpa [hprod] using suffix_exists T w hw
  choose suffix hmem hprod using hsuffix
  let B := Finset.univ.sup fun g : Reachable => (suffix g).length
  refine ⟨B, fun n => ?_⟩
  let (k : Fin (B + 1)) : Finite (RootedWalk S (n + k.val)) := finiteRootedWalk S _
  let (k : Fin (B + 1)) : Fintype (RootedWalk S (n + k.val)) := Fintype.ofFinite _
  let w (a : Fin n → Fin t) := List.ofFn (fun i => letter (a i))
  have hw (a) : ∀ s ∈ w a, s ∈ T := by
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨a i, rfl⟩
  let endpoint (a) : Reachable := ⟨(w a).prod, ⟨w a, hw a, rfl⟩⟩
  let extend (a) := w a ++ suffix (endpoint a)
  have hlen (a) : (extend a).length = n + (suffix (endpoint a)).length := by
    simp [extend, w]
  have hbound (a) : (suffix (endpoint a)).length < B + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun g => (suffix g).length) (Finset.mem_univ _))
  let build (a : Fin n → Fin t) : Σ k : Fin (B + 1), RootedWalk S (n + k.val) := by
    refine ⟨⟨(suffix (endpoint a)).length, hbound a⟩, 1, extend a, hlen a, ?_, ?_, ?_⟩
    · rw [show extend a = w a ++ suffix (endpoint a) from rfl, List.prod_append, hprod]
      exact mul_inv_cancel _
    · intro s hs
      have hST : ∀ a ∈ T, a ∈ S := by rintro _ ⟨i, rfl⟩; exact hS i
      rcases List.mem_append.mp hs with h | h
      · exact hST s (hw a s h)
      · exact hST s (hmem (endpoint a) s h)
    · apply cyclic_of_letters (T := T)
      · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact hT i j
      · intro s hs
        exact (List.mem_append.mp hs).elim (hw a s) (hmem (endpoint a) s)
  have hb : Function.Injective build := by
    intro a b h
    have hlist : extend a = extend b :=
      congrArg (fun z : Σ k : Fin (B + 1), RootedWalk S (n + k.val) => z.2.2.val) h
    have htake (c : Fin n → Fin t) : (extend c).take n = w c := by
      simpa only [extend, w, List.length_ofFn] using
        (List.take_append_length (l₁ := w c) (l₂ := suffix (endpoint c)))
    have hwab : w a = w b := (htake a).symm.trans ((congrArg (List.take n) hlist).trans (htake b))
    funext i
    apply letter.injective
    simpa [w] using congrArg (fun l : List G => l[i.val]?) hwab
  have h := Fintype.card_le_of_injective build hb
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_sigma] at h
  simpa only [Fintype.card_eq_nat_card, Nat.card_fin] using h

private instance (q : ℕ) [NeZero q] : Finite (ProjectiveGroup q) := by
  let : Finite (Quaternion (ZMod q)) := Finite.of_equiv _ (Quaternion.equivTuple _).symm
  let : Finite (Quaternion (ZMod q))ˣ := Finite.of_injective _ Units.val_injective
  exact Finite.of_surjective _ (QuotientGroup.mk'_surjective (scalarUnits q))

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance : Fact (Nat.Prime 37) := ⟨by decide⟩

/-- Fourteen norm-37 generators with real coordinate one and no inverse pairs modulo 13. -/
private def letters (i : Fin 14) : Quaternion ℤ :=
  let v : Fin 14 → ℤ × ℤ × ℤ := ![
    (6, 0, 0), (0, 6, 0), (0, 0, 6),
    (2, 4, 4), (2, 4, -4), (2, -4, 4), (2, -4, -4),
    (4, 2, 4), (4, 2, -4), (4, -2, 4), (4, -2, -4),
    (4, 4, 2), (4, 4, -2), (4, -4, 2)]
  ⟨1, (v i).1, (v i).2.1, (v i).2.2⟩

set_option maxRecDepth 10000 in
private theorem letters_distinguished : ∀ i, distinguished 37 (letters i) := by
  unfold distinguished
  simp only [Quaternion.normSq_def']
  decide

private def letterUnit (i : Fin 14) : (Quaternion (ZMod 13))ˣ := by
  let a := reduceQuaternion 13 (letters i)
  have hnorm : Quaternion.normSq a = (37 : ZMod 13) := by
    have h : Quaternion.normSq (letters i) = (37 : ℤ) := (letters_distinguished i).1
    rw [Quaternion.normSq_def']
    simpa only [a, reduceQuaternion, Quaternion.normSq_def', Int.cast_add, Int.cast_pow,
      Int.cast_ofNat] using congrArg (fun z : ℤ => (z : ZMod 13)) h
  let c : ZMod 13 := (37 : ZMod 13)⁻¹
  have hc : c * Quaternion.normSq a = 1 := by
    rw [hnorm]
    exact inv_mul_cancel₀ (by decide)
  refine ⟨a, c • star a, ?_, ?_⟩
  · rw [Algebra.mul_smul_comm, Quaternion.self_mul_star, Quaternion.smul_coe, hc]
    rfl
  · rw [Algebra.smul_mul_assoc, Quaternion.star_mul_self, Quaternion.smul_coe, hc]
    rfl

private def letterClass (i : Fin 14) : ProjectiveGroup 13 :=
  QuotientGroup.mk' (scalarUnits 13) (letterUnit i)

private theorem scalar_of_class_one {u : (Quaternion (ZMod 13))ˣ}
    (h : QuotientGroup.mk' (scalarUnits 13) u = 1) :
    ∃ r : ZMod 13, (u : Quaternion (ZMod 13)) = (r : Quaternion (ZMod 13)) := by
  have hmem : u ∈ scalarUnits 13 := (QuotientGroup.eq_one_iff u).mp h
  obtain ⟨r, hr⟩ := hmem
  exact ⟨r.val, (congrArg (fun x : (Quaternion (ZMod 13))ˣ => x.val) hr).symm⟩

set_option maxRecDepth 10000 in
private theorem letter_coords_injective : ∀ i j : Fin 14,
    (let a := reduceQuaternion 13 (letters i)
     let b := reduceQuaternion 13 (letters j)
     a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK) → i = j := by
  decide

private theorem letterClass_injective : Function.Injective letterClass := by
  intro i j h
  let u := letterUnit i
  let v := letterUnit j
  have h1 : QuotientGroup.mk' (scalarUnits 13) (u * v⁻¹) = 1 := by
    rw [map_mul, map_inv]
    change letterClass i * (letterClass j)⁻¹ = 1
    rw [h, mul_inv_cancel]
  obtain ⟨r, hr⟩ := scalar_of_class_one h1
  have huv : (u : Quaternion (ZMod 13)) = (r : Quaternion (ZMod 13)) * v := by
    have hh := congrArg (fun z : Quaternion (ZMod 13) => z * v.val) hr
    simpa only [← Units.val_mul, inv_mul_cancel_right] using hh
  have hreal := congrArg QuaternionAlgebra.re huv
  rw [Quaternion.coe_mul_eq_smul, Quaternion.re_smul] at hreal
  change (1 : ZMod 13) = r • (1 : ZMod 13) at hreal
  have hr1 : r = 1 := by simpa using hreal.symm
  rw [hr1, Quaternion.coe_one, one_mul] at huv
  exact letter_coords_injective i j ⟨congrArg QuaternionAlgebra.imI huv,
    congrArg QuaternionAlgebra.imJ huv, congrArg QuaternionAlgebra.imK huv⟩

set_option maxRecDepth 10000 in
private theorem letter_products_nonscalar : ∀ i j : Fin 14,
    let z := reduceQuaternion 13 (letters i) * reduceQuaternion 13 (letters j)
    z.imI ≠ 0 ∨ z.imJ ≠ 0 ∨ z.imK ≠ 0 := by
  decide

private theorem letterClass_no_inverse (i j : Fin 14) : letterClass i * letterClass j ≠ 1 := by
  intro h
  have h1 : QuotientGroup.mk' (scalarUnits 13) (letterUnit i * letterUnit j) = 1 := by
    rw [map_mul]
    exact h
  obtain ⟨r, hr⟩ := scalar_of_class_one h1
  have hI : (reduceQuaternion 13 (letters i) * reduceQuaternion 13 (letters j)).imI = 0 :=
    congrArg QuaternionAlgebra.imI hr
  have hJ : (reduceQuaternion 13 (letters i) * reduceQuaternion 13 (letters j)).imJ = 0 :=
    congrArg QuaternionAlgebra.imJ hr
  have hK : (reduceQuaternion 13 (letters i) * reduceQuaternion 13 (letters j)).imK = 0 :=
    congrArg QuaternionAlgebra.imK hr
  exact (letter_products_nonscalar i j).elim (fun h => h hI)
    (fun h => h.elim (fun h => h hJ) (fun h => h hK))

private theorem letterClass_mem (i : Fin 14) : letterClass i ∈ generators 37 13 :=
  ⟨letters i, letters_distinguished i, letterUnit i, rfl, rfl⟩

open AlgebraicGeometry CategoryTheory
open scoped BigOperators Polynomial

private theorem normalization_variables_le_one {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A)
    (hg : Function.Injective g) (hint : g.toRingHom.IsIntegral)
    (hdim : ringKrullDim A ≤ 1) : d ≤ 1 := by
  by_contra! h
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral R A := ⟨hint⟩
  have hlower := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := k) (Fin d)
  rw [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hlower
  have h2 : (↑(2 : ℕ) : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum R) :=
    calc
      _ ≤ (↑d : WithBot ℕ∞) := by exact_mod_cast (show 2 ≤ d by omega)
      _ ≤ _ := hlower
  obtain ⟨l, hlen⟩ := Order.le_krullDim_iff.mp h2
  obtain ⟨x, hx⟩ := hint.comap_surjective hg l.head
  let : x.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hx).symm⟩
  obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l x.asIdeal
  have := (Order.LTSeries.length_le_krullDim L).trans hdim
  rw [hL, hlen] at this
  norm_num at this

/-- Noether normalization gives at most one freely chosen coordinate. Above each value,
the images of a finite generating set satisfy monic equations of uniformly bounded degree. -/
private theorem affine_point_bound {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : ringKrullDim A ≤ 1) :
    ∃ C : ℕ, ∀ (L : Type) [Field L] [Finite L] [Algebra k L],
      Finite (A →ₐ[k] L) ∧ Nat.card (A →ₐ[k] L) ≤ C * Nat.card L := by
  classical
  by_cases hA : Nontrivial A
  · let := hA
    obtain ⟨d, g, hg, hgin⟩ := exists_integral_inj_algHom_of_fg k A
    have hd := normalization_variables_le_one d g hg hgin hdim
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
    have hint (x : ↥s) := hgin x.val
    choose P hmonic hroot using hint
    let C := ∏ x : ↥s, (P x).natDegree
    refine ⟨C, fun L _ _ _ => ?_⟩
    let := Fintype.ofFinite L
    let V := Fin d → L
    let roots (v : V) (x : ↥s) := ((P x).map (MvPolynomial.aeval v).toRingHom).roots.toFinset
    let values (f : A →ₐ[k] L) : V := fun i => f (g (MvPolynomial.X i))
    have heval (f : A →ₐ[k] L) : MvPolynomial.aeval (values f) = f.comp g := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [values]
    let pack (f : A →ₐ[k] L) : Σ v : V, (∀ x : ↥s, ↥(roots v x)) := by
      refine ⟨values f, fun x => ⟨f x.val, ?_⟩⟩
      dsimp [roots]
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots ((hmonic x).map _).ne_zero).mpr
      rw [Polynomial.IsRoot, Polynomial.eval_map, heval]
      have h0 := congrArg f.toRingHom (hroot x)
      rw [Polynomial.hom_eval₂, map_zero] at h0
      exact h0
    have hinj : Function.Injective pack := by
      intro f f' he
      have hval (x : ↥s) :
          f x.val = f' x.val :=
        congrArg (fun p : Σ v : V, (∀ x : ↥s, ↥(roots v x)) => (p.2 x).val) he
      apply AlgHom.ext
      intro a
      have ha : a ∈ Algebra.adjoin k (↑s : Set A) := by
        rw [hs]
        trivial
      apply (AlgHom.eqOn_adjoin_iff.mpr ?_) ha
      exact fun x hx => hval ⟨x, hx⟩
    refine ⟨Finite.of_injective pack hinj, (Nat.card_le_card_of_injective pack hinj).trans ?_⟩
    have hfiber (v : V) : Nat.card (∀ x : ↥s, ↥(roots v x)) ≤ C := by
      rw [Nat.card_pi]
      apply Finset.prod_le_prod'
      intro x _
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans ((P x).card_roots_map_le_natDegree)
    calc
      _ = ∑ v : V, Nat.card (∀ x : ↥s, ↥(roots v x)) := Nat.card_sigma
      _ ≤ ∑ _v : V, C := Finset.sum_le_sum fun v _ => hfiber v
      _ = C * (Nat.card L) ^ d := by
        simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, V, Nat.card_fun, Nat.card_fin, Nat.mul_comm]
      _ ≤ C * Nat.card L := by
        have hL : 1 ≤ Nat.card L := Nat.card_pos
        apply Nat.mul_le_mul_left
        simpa using Nat.pow_le_pow_right hL hd
  · refine ⟨0, fun L _ _ _ => ?_⟩
    let : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    let : IsEmpty (A →ₐ[k] L) := ⟨fun f => (show (0 : L) ≠ 1 from zero_ne_one)
      (by simpa using congrArg f (Subsingleton.elim (0 : A) 1))⟩
    exact ⟨inferInstance, by simp⟩

/-- Assign a point to a chart containing its image and count the lifts in that chart. -/
private theorem finite_cover_bound (q : ℕ) [Fact q.Prime] {X : Scheme}
    (f : X ⟶ fieldSpec (ZMod q)) [LocallyOfFiniteType f] [CompactSpace X]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → Nat.card (ExtensionPoints q f n) ≤ C * q ^ n := by
  classical
  let U := X.affineOpenCover.openCover.finiteSubcover
  let A (i : U.I₀) : CommRingCat := X.affineOpenCover.X (X.affineOpenCover.openCover.idx i.val)
  let j (i : U.I₀) : Spec (A i) ⟶ X := U.f i
  let (i : U.I₀) : IsOpenImmersion (j i) := inferInstanceAs (IsOpenImmersion (U.f i))
  let base (i : U.I₀) : ZMod q →+* A i := (Spec.homEquiv (j i ≫ f)).hom
  let (i : U.I₀) : Algebra (ZMod q) (A i) := (base i).toAlgebra
  have ht (i : U.I₀) : Algebra.FiniteType (ZMod q) (A i) := by
    let : LocallyOfFiniteType (j i ≫ f) := inferInstanceAs (LocallyOfFiniteType (U.f i ≫ f))
    have hs : Spec.map (CommRingCat.ofHom (base i)) = j i ≫ f :=
      Spec.homEquiv.symm_apply_apply _
    have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (base i))) := hs ▸ ‹_›
    exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hft)
  have hdimA (i : U.I₀) : ringKrullDim (A i) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (U.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hdim
  have hC (i : U.I₀) := @affine_point_bound (ZMod q) (A i) _ _ _ (ht i) (hdimA i)
  choose C hC using hC
  refine ⟨∑ i, C i, fun n hn => ?_⟩
  let L := GaloisField q n
  let P (i : U.I₀) := A i →ₐ[ZMod q] L
  let (i : U.I₀) : Finite (P i) := (hC i L).1
  let point := (⊥ : PrimeSpectrum L)
  let idx (x : ExtensionPoints q f n) := U.idx (x.val point)
  have hsubset (x : ExtensionPoints q f n) : Set.range x.val ⊆ Set.range (j (idx x)) := by
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u point]
    exact U.covers (x.val point)
  let lift (x : ExtensionPoints q f n) : fieldSpec L ⟶ Spec (A (idx x)) :=
    IsOpenImmersion.lift (j (idx x)) x.val (hsubset x)
  let pack (x : ExtensionPoints q f n) : Σ i, P i :=
    ⟨idx x, ⟨(Spec.homEquiv (lift x)).hom,
      fun r => RingHom.congr_fun (Subsingleton.elim
        ((Spec.homEquiv (lift x)).hom.comp (base (idx x))) (algebraMap (ZMod q) L)) r⟩⟩
  have hpack : Function.Injective pack := by
    intro x y h
    let hf (a : Σ i, P i) : fieldSpec L ⟶ X :=
      Spec.map (CommRingCat.ofHom a.2.toRingHom) ≫ j a.1
    have hcomp (x : ExtensionPoints q f n) : hf (pack x) = x.val := by
      simp only [hf, pack]
      rw [show CommRingCat.ofHom (Spec.homEquiv (lift x)).hom = Spec.homEquiv (lift x) from
        CommRingCat.hom_ext rfl,
        show Spec.map (Spec.homEquiv (lift x)) = lift x from
        Spec.homEquiv.symm_apply_apply _]
      exact IsOpenImmersion.lift_fac _ _ _
    exact Subtype.ext ((hcomp x).symm.trans ((congrArg hf h).trans (hcomp y)))
  have hL := GaloisField.card (p := q) (n := n) hn.ne'
  calc
    _ ≤ Nat.card (Σ i : U.I₀, P i) := Nat.card_le_card_of_injective pack hpack
    _ = ∑ i, Nat.card (P i) := Nat.card_sigma
    _ ≤ ∑ i, C i * Nat.card L := Finset.sum_le_sum fun i _ => (hC i L).2
    _ = _ := by rw [← Finset.sum_mul, hL]

end OMA.S_mo_159235

open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159235.main) := by
  intro h
  have hns : ¬ IsSquare (37 : ZMod 13) := by
    change ¬ ∃ x : ZMod 13, (37 : ZMod 13) = x * x
    decide
  obtain ⟨X, f, _, _, hft, hcompact, hdim, heq⟩ :=
    h 37 13 (by decide) (by decide) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using hns)
  let := hft
  let := hcompact
  obtain ⟨C, hC⟩ := finite_cover_bound 13 f (le_of_eq hdim)
  obtain ⟨B, hB⟩ := count_walks (generators 37 13) ⟨letterClass, letterClass_injective⟩
    letterClass_mem letterClass_no_inverse
  let D := ∑ k : Fin (B + 1), C * 13 ^ k.val
  have hbounded (n : ℕ) (hn : 0 < n) : 14 ^ n ≤ D * 13 ^ n :=
    calc
      _ ≤ ∑ k : Fin (B + 1), Nat.card (RootedWalk (generators 37 13) (n + k.val)) := hB n
      _ = ∑ k : Fin (B + 1), Nat.card (ExtensionPoints 13 f (n + k.val)) :=
        Finset.sum_congr rfl fun k _ => heq _ (by omega)
      _ ≤ ∑ k : Fin (B + 1), C * 13 ^ (n + k.val) :=
        Finset.sum_le_sum fun k _ => hC _ (by omega)
      _ = D * 13 ^ n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_add]
        ring
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((D : ℝ) + 1)
    (show (1 : ℝ) < 14 / 13 by norm_num)
  let n := m + 1
  have hm' : (D : ℝ) < (14 / 13 : ℝ) ^ n := by
    have hle : (14 / 13 : ℝ) ^ m ≤ (14 / 13 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
    linarith
  have hcast : (14 : ℝ) ^ n ≤ (D : ℝ) * 13 ^ n := by
    exact_mod_cast hbounded n (Nat.succ_pos m)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hm'
  exact (not_lt_of_ge hcast) hm'
