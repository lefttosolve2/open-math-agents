import OMAStatements.S_mo_157268
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two

/-
Crux. For every field F, put G = GL(2,F) and X = G / borelSubgroup2 F.
For all x y u v in X, if x = y if and only if u = v, then there exists
g in G such that g • x = u and g • y = v.
-/

open OMA.S_mo_157268
open scoped MatrixGroups Pointwise OnePoint BigOperators

noncomputable section

private abbrev Cosets (F : Type*) [Field F] :=
  Matrix.GeneralLinearGroup (Fin 2) F ⧸ borelSubgroup2 F

private theorem onePoint_pair {F : Type*} [Field F] [DecidableEq F]
    (x y : OnePoint F) (h : x ≠ y) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
      g • (∞ : OnePoint F) = x ∧ g • ((0 : F) : OnePoint F) = y := by
  cases x with
  | infty =>
    cases y with
    | infty => exact (h rfl).elim
    | coe t =>
      let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![1, t; 0, 1]) (by
        simp [Matrix.det_fin_two])
      refine ⟨g, ?_, ?_⟩
      · rw [OnePoint.smul_infty_eq_self_iff]
        rfl
      · rw [OnePoint.smul_some_eq_ite]
        change (if (0 : F) * 0 + 1 = 0 then ∞ else OnePoint.some ((1 * 0 + t) / (0 * 0 + 1))) = OnePoint.some t
        simp
  | coe s =>
    cases y with
    | infty =>
      let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![s, 1; 1, 0]) (by
        simp [Matrix.det_fin_two])
      refine ⟨g, ?_, ?_⟩
      · rw [OnePoint.smul_infty_eq_ite]
        change (if (1 : F) = 0 then ∞ else OnePoint.some (s / 1)) = OnePoint.some s
        simp
      · rw [OnePoint.smul_some_eq_ite]
        change (if (1 : F) * 0 + 0 = 0 then ∞ else OnePoint.some ((s * 0 + 1) / (1 * 0 + 0))) = ∞
        simp
    | coe t =>
      have hst : s ≠ t := fun e => h (congrArg OnePoint.some e)
      let g := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![s, t; 1, 1]) (by
        simpa [Matrix.det_fin_two, sub_eq_zero] using hst)
      refine ⟨g, ?_, ?_⟩
      · rw [OnePoint.smul_infty_eq_ite]
        change (if (1 : F) = 0 then ∞ else OnePoint.some (s / 1)) = OnePoint.some s
        simp
      · rw [OnePoint.smul_some_eq_ite]
        change (if (1 : F) * 0 + 1 = 0 then ∞ else OnePoint.some ((s * 0 + t) / (1 * 0 + 1))) = OnePoint.some t
        simp

private theorem borel_stabilizer {F : Type*} [Field F] [DecidableEq F] :
    borelSubgroup2 F =
      MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin 2) F) (∞ : OnePoint F) := by
  ext g
  exact OnePoint.smul_infty_eq_self_iff.symm

private def cosetPoint {F : Type*} [Field F] [DecidableEq F] :
    Cosets F → OnePoint F :=
  Quotient.lift (fun g : Matrix.GeneralLinearGroup (Fin 2) F => g • (∞ : OnePoint F))
    (fun a b hab => by
      have hs : a⁻¹ * b ∈ borelSubgroup2 F := QuotientGroup.leftRel_apply.mp hab
      rw [borel_stabilizer] at hs
      change (a⁻¹ * b) • (∞ : OnePoint F) = ∞ at hs
      rw [mul_smul] at hs
      simpa using (congrArg (a • ·) hs).symm)

private theorem cosetPoint_smul {F : Type*} [Field F] [DecidableEq F]
    (g : Matrix.GeneralLinearGroup (Fin 2) F) (x : Cosets F) :
    cosetPoint (g • x) = g • cosetPoint x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    exact mul_smul g a (∞ : OnePoint F)

private theorem cosetPoint_bijective {F : Type*} [Field F] [DecidableEq F] :
    Function.Bijective (@cosetPoint F _ _) := by
  constructor
  · intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        intro h
        change a • (∞ : OnePoint F) = b • (∞ : OnePoint F) at h
        apply QuotientGroup.eq.mpr
        rw [borel_stabilizer]
        change (a⁻¹ * b) • (∞ : OnePoint F) = ∞
        rw [mul_smul, ← h, inv_smul_smul]
  · intro x
    by_cases hx : x = ∞
    · subst x
      exact ⟨QuotientGroup.mk 1, one_smul _ _⟩
    · obtain ⟨g, hg, _⟩ := onePoint_pair x ∞ hx
      exact ⟨QuotientGroup.mk g, hg⟩

private theorem coset_pair {F : Type*} [Field F]
    (x y u v : Cosets F) (h : (x = y) ↔ (u = v)) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) F, g • x = u ∧ g • y = v := by
  classical
  have inj : Function.Injective (@cosetPoint F _ _) := cosetPoint_bijective.1
  rcases eq_or_ne x y with rfl | hxy
  · have huv := h.mp rfl
    subst v
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction u using QuotientGroup.induction_on with
      | H b =>
        refine ⟨b * a⁻¹, ?_, ?_⟩ <;>
          apply inj <;> rw [cosetPoint_smul, mul_smul] <;>
          change b • (a⁻¹ • (a • (∞ : OnePoint F))) = b • (∞ : OnePoint F) <;>
          rw [inv_smul_smul]
  · have huv : u ≠ v := fun huv => hxy (h.mpr huv)
    obtain ⟨a, ha, hb⟩ := onePoint_pair (cosetPoint x) (cosetPoint y) (fun he => hxy (inj he))
    obtain ⟨b, hc, hd⟩ := onePoint_pair (cosetPoint u) (cosetPoint v) (fun he => huv (inj he))
    refine ⟨b * a⁻¹, inj ?_, inj ?_⟩
    · rw [cosetPoint_smul, mul_smul, ← ha, inv_smul_smul, hc]
    · rw [cosetPoint_smul, mul_smul, ← hb, inv_smul_smul, hd]

local instance cosetsFintype (F : Type*) [Field F] [Fintype F] :
    Fintype (Cosets F) := by
  classical
  exact Fintype.ofEquiv (OnePoint F) (Equiv.ofBijective cosetPoint cosetPoint_bijective).symm

private theorem cosets_card (F : Type*) [Field F] [Fintype F] :
    Fintype.card (Cosets F) = Fintype.card F + 1 := by
  classical
  rw [Fintype.card_congr (Equiv.ofBijective cosetPoint cosetPoint_bijective)]
  exact Fintype.card_option

private theorem cosets_distinct (F : Type*) [Field F] : ∃ x y : Cosets F, x ≠ y := by
  classical
  obtain ⟨x, hx⟩ := cosetPoint_bijective.2 (∞ : OnePoint F)
  obtain ⟨y, hy⟩ := cosetPoint_bijective.2 (OnePoint.some (0 : F))
  exact ⟨x, y, fun h => OnePoint.infty_ne_coe _ (hx.symm.trans ((congrArg cosetPoint h).trans hy))⟩

private def heckeGen {n : ℕ} {k : Type*} [CommRing k] {q : k}
    (i : Fin (n - 1)) : HeckeAlgebra n k q :=
  RingQuot.mkAlgHom k (HeckeRel n k q) (FreeAlgebra.ι k i)

private theorem heckeQuad {n : ℕ} {k : Type*} [CommRing k] {q : k} (i : Fin (n - 1)) :
    heckeGen (q := q) i * heckeGen i = (q - 1) • heckeGen i + q • 1 := by
  simpa [heckeGen] using RingQuot.mkAlgHom_rel k (HeckeRel.quad (q := q) i)

private theorem heckeBraid {n : ℕ} {k : Type*} [CommRing k] {q : k}
    (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    heckeGen (q := q) i * heckeGen j * heckeGen i = heckeGen j * heckeGen i * heckeGen j := by
  simpa [heckeGen] using RingQuot.mkAlgHom_rel k (HeckeRel.braid (q := q) i j h)

private def heckeLift {n : ℕ} {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]
    {q : k} (f : Fin (n - 1) → A)
    (hq : ∀ i, f i * f i = (q - 1) • f i + q • 1)
    (hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i) :
    HeckeAlgebra n k q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, by
    intro x y h
    cases h with
    | quad i => simpa using hq i
    | braid i j hij => simpa using hb i j hij
    | comm i j hij => simpa using hc i j hij⟩

private theorem heckeLift_gen {n : ℕ} {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]
    {q : k} (f : Fin (n - 1) → A) (hq) (hb) (hc) (i : Fin (n - 1)) :
    heckeLift (q := q) f hq hb hc (heckeGen i) = f i := by
  simp [heckeLift, heckeGen]

private theorem hecke2_span {k : Type*} [CommRing k] (q : k) (z : HeckeAlgebra 2 k q) :
    ∃ a b : k, z = a • 1 + b • heckeGen (0 : Fin (2 - 1)) := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective k (HeckeRel 2 k q) z
  let T : HeckeAlgebra 2 k q := heckeGen (0 : Fin (2 - 1))
  let mp := RingQuot.mkAlgHom k (HeckeRel 2 k q)
  change ∃ a b : k, mp w = a • 1 + b • T
  induction w using FreeAlgebra.induction with
  | grade0 a =>
    exact ⟨a, 0, by simp [mp, Algebra.algebraMap_eq_smul_one]⟩
  | grade1 i =>
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact ⟨0, 1, by simp [mp, T, heckeGen]⟩
  | add x y hx hy =>
    obtain ⟨a, b, hx⟩ := hx
    obtain ⟨c, d, hy⟩ := hy
    exact ⟨a + c, b + d, by rw [map_add, hx, hy, add_smul, add_smul]; ac_rfl⟩
  | mul x y hx hy =>
    obtain ⟨a, b, hx⟩ := hx
    obtain ⟨c, d, hy⟩ := hy
    have hT : T * T = (q - 1) • T + q • 1 := heckeQuad _
    refine ⟨a * c + b * d * q, a * d + b * c + b * d * (q - 1), ?_⟩
    rw [map_mul, hx, hy]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hT, smul_add, smul_smul, add_smul, mul_assoc]
    module

private def allSum (X k : Type*) [Fintype X] [CommRing k] : Module.End k (X → k) where
  toFun v _ := ∑ y, v y
  map_add' v w := by
    funext x
    exact Finset.sum_add_distrib
  map_smul' a v := by
    funext x
    exact (Finset.mul_sum _ _ _).symm

private theorem allSum_sq (X k : Type*) [Fintype X] [CommRing k] :
    allSum X k * allSum X k = (Fintype.card X : k) • allSum X k := by
  apply LinearMap.ext
  intro v
  funext x
  change (∑ _y : X, ∑ z : X, v z) = (Fintype.card X : k) * ∑ z : X, v z
  simp

private def allSumEquivariant (F k : Type*) [Field F] [Fintype F] [CommRing k] :
    inducedBorelEnd F k :=
  ⟨allSum (Cosets F) k, by
    intro g v x
    change (∑ y, v (g⁻¹ • y)) = ∑ y, v y
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) v⟩

private def adjacency (F k : Type*) [Field F] [Fintype F] [CommRing k] :
    inducedBorelEnd F k :=
  allSumEquivariant F k - 1

private theorem adjacency_quad (F k : Type*) [Field F] [Fintype F] [CommRing k] :
    adjacency F k * adjacency F k =
      ((Fintype.card F : k) - 1) • adjacency F k + (Fintype.card F : k) • 1 := by
  apply Subtype.ext
  let J := allSum (Cosets F) k
  change (J - 1) * (J - 1) =
    ((Fintype.card F : k) - 1) • (J - 1) + (Fintype.card F : k) • 1
  have hJ : J * J = ((Fintype.card F : k) + 1) • J := by
    rw [allSum_sq, cosets_card, Nat.cast_add, Nat.cast_one]
  simp only [sub_mul, mul_sub, mul_one, one_mul, hJ]
  module

private def delta {X : Type*} [DecidableEq X] (k : Type*) [CommRing k] (y : X) : X → k :=
  Pi.single y 1

private theorem allSum_single {X k : Type*} [Fintype X] [DecidableEq X] [CommRing k]
    (x y : X) : allSum X k (delta k y) x = 1 := by
  change (∑ z : X, delta k y z) = 1
  simp [delta, Pi.single_apply]

private theorem adjacency_single {F k : Type*} [Field F] [Fintype F] [CommRing k]
    [DecidableEq (Cosets F)] (x y : Cosets F) :
    (adjacency F k).1 (delta k y) x = if x = y then 0 else 1 := by
  change allSum (Cosets F) k (delta k y) x - delta k y x = _
  rw [allSum_single]
  by_cases h : x = y <;> simp [delta, Pi.single_apply, h, eq_comm]

private theorem entry_invariant {F k : Type*} [Field F] [Fintype F] [CommRing k]
    [DecidableEq (Cosets F)] (φ : inducedBorelEnd F k) (x y u v : Cosets F)
    (h : (x = y) ↔ (u = v)) :
    φ.1 (delta k y) x = φ.1 (delta k v) u := by
  obtain ⟨g, rfl, rfl⟩ := coset_pair x y u v h
  have hφ : ∀ (g : Matrix.GeneralLinearGroup (Fin 2) F) (w : Cosets F → k) (z : Cosets F),
      φ.1 (fun t => w (g⁻¹ • t)) z = φ.1 w (g⁻¹ • z) := φ.2
  have he : (fun t => delta k y (g⁻¹ • t)) = delta k (g • y) := by
    funext t
    have ht : g⁻¹ • t = y ↔ t = g • y := by
      constructor
      · intro hh
        rw [← hh, smul_inv_smul]
      · rintro rfl
        rw [inv_smul_smul]
    simp only [delta, Pi.single_apply, ht]
  simpa only [he, inv_smul_smul] using (hφ g (delta k y) (g • x)).symm

private theorem end_ext_single {X k : Type*} [Fintype X] [DecidableEq X] [CommRing k]
    (S T : Module.End k (X → k)) (h : ∀ x, S (delta k x) = T (delta k x)) :
    S = T := by
  apply LinearMap.ext
  intro v
  have hv : (∑ x : X, v x • delta k x) = v := by
    simpa only [delta, ← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single v
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hv]
  simp only [map_sum, LinearMap.map_smul, h]

private theorem end_span {F k : Type*} [Field F] [Fintype F] [CommRing k]
    (φ : inducedBorelEnd F k) : ∃ a b : k, φ = a • 1 + b • adjacency F k := by
  classical
  obtain ⟨u, v, huv⟩ := cosets_distinct F
  refine ⟨φ.1 (delta k u) u, φ.1 (delta k v) u, ?_⟩
  apply Subtype.ext
  apply end_ext_single
  intro y
  funext x
  change φ.1 (delta k y) x =
    (φ.1 (delta k u) u) * delta k y x +
    (φ.1 (delta k v) u) * (adjacency F k).1 (delta k y) x
  rw [adjacency_single]
  by_cases h : x = y
  · rw [entry_invariant φ x y u u (by simp [h])]
    simp [delta, Pi.single_apply, h]
  · rw [entry_invariant φ x y u v (by simp [h, huv])]
    simp [delta, Pi.single_apply, h, eq_comm]

private theorem rankTwo (F : Type*) [Field F] [Fintype F] (k : Type*) [CommRing k] :
    Nonempty (HeckeAlgebra 2 k (Fintype.card F : k) ≃ₐ[k] inducedBorelEnd F k) := by
  classical
  let f : HeckeAlgebra 2 k (Fintype.card F : k) →ₐ[k] inducedBorelEnd F k :=
    heckeLift (n := 2) (fun _ => adjacency F k) (fun _ => adjacency_quad F k)
      (by intros; rfl) (by intros; rfl)
  have hf : f (heckeGen (0 : Fin (2 - 1))) = adjacency F k := heckeLift_gen _ _ _ _ _
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y h
    obtain ⟨a,b,rfl⟩ := hecke2_span _ x
    obtain ⟨c,d,rfl⟩ := hecke2_span _ y
    simp only [map_add, map_smul, map_one, hf] at h
    obtain ⟨u,v,huv⟩ := cosets_distinct F
    have hab (z : Cosets F) := congrArg
      (fun φ : inducedBorelEnd F k => φ.1 (delta k z) u) h
    have hac : a = c := by
      have hh := hab u
      change a * delta k u u + b * (adjacency F k).1 (delta k u) u =
        c * delta k u u + d * (adjacency F k).1 (delta k u) u at hh
      rw [adjacency_single] at hh
      simpa [delta] using hh
    have hbd : b = d := by
      have hh := hab v
      change a * delta k v u + b * (adjacency F k).1 (delta k v) u =
        c * delta k v u + d * (adjacency F k).1 (delta k v) u at hh
      rw [adjacency_single] at hh
      simpa [delta, Pi.single_apply, huv, eq_comm] using hh
    rw [hac, hbd]
  · intro φ
    obtain ⟨a,b,rfl⟩ := end_span φ
    exact ⟨a • 1 + b • heckeGen (0 : Fin (2 - 1)), by simp [hf]⟩

private abbrev S3 := Equiv.Perm (Fin 3)

private def s : S3 := Equiv.swap 0 1

private def t : S3 := Equiv.swap 1 2

private def word {A : Type*} [Monoid A] (a b : A) (i : Fin 6) : A :=
  match i.val with
  | 0 => 1
  | 1 => a
  | 2 => b
  | 3 => a * b
  | 4 => b * a
  | _ => a * b * a

private def rightS (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | _ => 3

private def rightT (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 5
  | _ => 4

private theorem word_mul_s {A : Type*} [Monoid A] (a b : A) (ha : a * a = 1)
    (i : Fin 6) : word a b i * a = word a b (rightS i) := by
  fin_cases i <;> simp [word, rightS, mul_assoc, ha]

private theorem word_mul_t {A : Type*} [Monoid A] (a b : A) (hb : b * b = 1)
    (hab : a * b * a = b * a * b)
    (i : Fin 6) : word a b i * b = word a b (rightT i) := by
  fin_cases i
  · exact one_mul b
  · rfl
  · exact hb
  · change (a * b) * b = a
    rw [mul_assoc, hb, mul_one]
  · exact hab.symm
  · change a * b * a * b = b * a
    rw [hab, mul_assoc (b * a), hb, mul_one]

private theorem ss : s * s = 1 := by decide
private theorem tt : t * t = 1 := by decide
private theorem sts : s * t * s = t * s * t := by decide

private theorem permWord_bijective : Function.Bijective (word s t) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, ?_⟩
  · have h : ∀ i j : Fin 6, word s t i = word s t j → i = j := by decide
    exact h
  · simp [S3, Fintype.card_perm]
    decide

private def permWord : Fin 6 ≃ S3 := Equiv.ofBijective (word s t) permWord_bijective

private def permPresent {A : Type*} [Monoid A] (a b : A)
    (ha : a * a = 1) (hb : b * b = 1) (hab : a * b * a = b * a * b) : S3 →* A := by
  let f : S3 → A := fun x => word a b (permWord.symm x)
  have hw (i : Fin 6) : f (word s t i) = word a b i := by
    change word a b (permWord.symm (permWord i)) = _
    rw [Equiv.symm_apply_apply]
  have hOne : f 1 = 1 := hw 0
  have hS (x : S3) : f (x * s) = f x * a := by
    obtain ⟨i, rfl⟩ := permWord_bijective.2 x
    rw [word_mul_s s t ss, hw, hw, word_mul_s a b ha]
  have hT (x : S3) : f (x * t) = f x * b := by
    obtain ⟨i, rfl⟩ := permWord_bijective.2 x
    rw [word_mul_t s t tt sts, hw, hw, word_mul_t a b hb hab]
  refine { toFun := f, map_one' := hOne, map_mul' := ?_ }
  intro x y
  obtain ⟨i, rfl⟩ := permWord_bijective.2 y
  rw [hw]
  fin_cases i
  · change f (x * 1) = f x * 1
    rw [mul_one, mul_one]
  · exact hS x
  · exact hT x
  · change f (x * (s * t)) = f x * (a * b)
    simp only [← mul_assoc, hS, hT]
  · change f (x * (t * s)) = f x * (b * a)
    simp only [← mul_assoc, hS, hT]
  · change f (x * (s * t * s)) = f x * (a * b * a)
    simp only [← mul_assoc, hS, hT]

private theorem permPresent_word {A : Type*} [Monoid A] (a b : A)
    (ha) (hb) (hab) (i : Fin 6) :
    permPresent a b ha hb hab (word s t i) = word a b i := by
  change word a b (permWord.symm (permWord i)) = _
  rw [Equiv.symm_apply_apply]

private theorem map_word {A B : Type*} [Monoid A] [Monoid B] (f : A →* B)
    (a b : A) (i : Fin 6) : f (word a b i) = word (f a) (f b) i := by
  fin_cases i <;> simp [word]

private theorem hecke_hom_ext {n : ℕ} {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]
    {q : k} {f g : HeckeAlgebra n k q →ₐ[k] A}
    (h : ∀ i : Fin (n - 1), f (heckeGen i) = g (heckeGen i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  exact h i

private theorem permAlg_ext {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]
    {f g : MonoidAlgebra k S3 →ₐ[k] A}
    (hs : f (MonoidAlgebra.of k S3 s) = g (MonoidAlgebra.of k S3 s))
    (ht : f (MonoidAlgebra.of k S3 t) = g (MonoidAlgebra.of k S3 t)) : f = g := by
  apply MonoidAlgebra.algHom_ext
  · intro x
    obtain ⟨i, rfl⟩ := permWord_bijective.2 x
    change ((f : MonoidAlgebra k S3 →* A).comp (MonoidAlgebra.of k S3)) (word s t i) =
      ((g : MonoidAlgebra k S3 →* A).comp (MonoidAlgebra.of k S3)) (word s t i)
    rw [map_word, map_word]
    change word (f (MonoidAlgebra.of k S3 s)) (f (MonoidAlgebra.of k S3 t)) i =
      word (g (MonoidAlgebra.of k S3 s)) (g (MonoidAlgebra.of k S3 t)) i
    rw [hs, ht]
  · apply AlgHom.ext
    intro a
    exact (f.commutes a).trans (g.commutes a).symm

private theorem rankThreeOne (k : Type*) [CommRing k] :
    Nonempty (HeckeAlgebra 3 k 1 ≃ₐ[k] MonoidAlgebra k S3) := by
  let a : HeckeAlgebra 3 k 1 := heckeGen (0 : Fin (3 - 1))
  let b : HeckeAlgebra 3 k 1 := heckeGen (1 : Fin (3 - 1))
  have ha : a * a = 1 := by simpa using heckeQuad (q := (1 : k)) (0 : Fin (3 - 1))
  have hb : b * b = 1 := by simpa using heckeQuad (q := (1 : k)) (1 : Fin (3 - 1))
  have hab : a * b * a = b * a * b := heckeBraid _ _ (by decide)
  let of := MonoidAlgebra.of k S3
  let gen : Fin (3 - 1) → S3 := fun i => if i = 0 then s else t
  let f : HeckeAlgebra 3 k 1 →ₐ[k] MonoidAlgebra k S3 :=
    heckeLift (n := 3) (of ∘ gen) (by
      intro i
      simp only [Function.comp_apply, sub_self, zero_smul, one_smul, zero_add, ← map_mul]
      have hh : gen i * gen i = 1 := by
        by_cases hi : i = 0 <;> simp [gen, hi, ss, tt]
      rw [hh, map_one]) (by
      intro i j hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        omega
      subst i
      subst j
      simp [gen, ← map_mul, sts]) (by
      intro i j hij
      omega)
  let g := MonoidAlgebra.lift k (HeckeAlgebra 3 k 1) S3 (permPresent a b ha hb hab)
  have fs : f a = of s := by
    change f (heckeGen (0 : Fin (3 - 1))) = _
    rw [show f (heckeGen (0 : Fin (3 - 1))) = (of ∘ gen) 0 from heckeLift_gen _ _ _ _ _]
    rfl
  have ft : f b = of t := by
    change f (heckeGen (1 : Fin (3 - 1))) = _
    rw [show f (heckeGen (1 : Fin (3 - 1))) = (of ∘ gen) 1 from heckeLift_gen _ _ _ _ _]
    rfl
  have gs : g (of s) = a := by
    change g (MonoidAlgebra.single (word s t 1) 1) = a
    simp only [g, MonoidAlgebra.lift_single, one_smul]
    exact permPresent_word a b ha hb hab 1
  have gt : g (of t) = b := by
    change g (MonoidAlgebra.single (word s t 2) 1) = b
    simp only [g, MonoidAlgebra.lift_single, one_smul]
    exact permPresent_word a b ha hb hab 2
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply permAlg_ext
    · exact (congrArg f gs).trans fs
    · exact (congrArg f gt).trans ft
  · apply hecke_hom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by
      have hh : i.val = 0 ∨ i.val = 1 := by omega
      exact hh.imp Fin.ext Fin.ext
    rcases hi with rfl | rfl
    · exact (congrArg g fs).trans gs
    · exact (congrArg g ft).trans gt

private theorem primeParameter (p : ℕ) [hp : Fact p.Prime]
    (k : Type*) [Field k] [CharP k p] (n a : ℕ) (ha : a.Coprime p) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ (ℓ : k) = (a : k) ∧
      Nonempty (HeckeAlgebra n k (a : k) ≃ₐ[k] HeckeAlgebra n k (ℓ : k)) := by
  obtain ⟨ℓ, hlt, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq p hp.out.ne_zero ha
  have hcast : (ℓ : k) = (a : k) := by
    have h : (ℓ : ZMod p) = (a : ZMod p) := (ZMod.natCast_eq_natCast_iff ℓ a p).2 hmod
    simpa using congrArg (ZMod.castHom (dvd_refl p) k) h
  refine ⟨ℓ, hprime, hlt.ne', hcast, ?_⟩
  rw [hcast]
  exact ⟨AlgEquiv.refl⟩

private theorem finiteFieldWitness :
    ∃ (k : Type) (_ : Field k) (_ : CharP k 2) (q : k),
      q ^ 2 + q + 1 = 0 ∧ q ≠ 1 ∧ q ^ 3 = 1 := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 2
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hsmall : ({0, 1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hcard, Finset.card_pair zero_ne_one]
    decide
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hq0 : q ≠ 0 := fun h => hq (by simp [h])
  have hq1 : q ≠ 1 := fun h => hq (by simp [h])
  have hcube := FiniteField.pow_card_sub_one_eq_one q hq0
  rw [hcard] at hcube
  change q ^ 3 = 1 at hcube
  have hprod : (q - 1) * (q ^ 2 + q + 1) = 0 := by
    calc
      _ = q ^ 3 - 1 := by ring
      _ = 0 := by rw [hcube, sub_self]
  exact ⟨K, inferInstance, inferInstance, q,
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hq1), hq1, hcube⟩

private def constantCharacter {k : Type*} [CommRing k] (q a : k)
    (h : a * a = (q - 1) * a + q) : HeckeAlgebra 3 k q →ₐ[k] k :=
  heckeLift (n := 3) (fun _ => a) (fun _ => by simpa [smul_eq_mul] using h)
    (by intros; rfl) (by intros; rfl)

private theorem distinctCharacters {k : Type*} [Field k] [CharP k 2] {q : k} (hq : q ≠ 1) :
    ∃ χ₁ χ₂ : HeckeAlgebra 3 k q →ₐ[k] k, χ₁ ≠ χ₂ := by
  have h1 : (1 : k) * 1 = (q - 1) * 1 + q := by
    simp only [CharTwo.sub_eq_add, mul_one]
    rw [add_right_comm q 1 q, CharTwo.add_self_eq_zero, zero_add]
  let c := constantCharacter q 1 h1
  let d := constantCharacter q q (by ring)
  refine ⟨c, d, ?_⟩
  intro h
  have he := AlgHom.congr_fun h (heckeGen (0 : Fin (3 - 1)))
  change c (heckeGen (0 : Fin (3 - 1))) = d (heckeGen (0 : Fin (3 - 1))) at he
  have hc : c (heckeGen (0 : Fin (3 - 1))) = 1 := heckeLift_gen _ _ _ _ _
  have hd : d (heckeGen (0 : Fin (3 - 1))) = q := heckeLift_gen _ _ _ _ _
  rw [hc, hd] at he
  exact hq he.symm

private theorem permCharacter_unique {k : Type*} [Field k] [CharP k 2]
    (χ₁ χ₂ : MonoidAlgebra k S3 →ₐ[k] k) : χ₁ = χ₂ := by
  have hχ (χ : MonoidAlgebra k S3 →ₐ[k] k) (x : S3) (hx : x * x = 1) :
      χ (MonoidAlgebra.of k S3 x) = 1 := by
    apply (mul_self_eq_one_iff.mp ?_).elim id
    · simp [CharTwo.neg_eq]
    · rw [← map_mul, ← map_mul, hx, map_one, map_one]
  exact permAlg_ext ((hχ χ₁ s ss).trans (hχ χ₂ s ss).symm)
    ((hχ χ₁ t tt).trans (hχ χ₂ t tt).symm)

private theorem primePowerCast {k : Type*} [Field k] [CharP k 2] (ℓ m : ℕ)
    (h : ℓ.Prime) (h2 : ℓ ≠ 2) : ((ℓ ^ m : ℕ) : k) = 1 := by
  have hmod : ℓ % 2 = 1 := Nat.odd_iff.mp (h.odd_of_ne_two h2)
  rw [Nat.cast_pow, CharTwo.natCast_eq_mod ℓ, hmod, Nat.cast_one, one_pow]

private theorem notPermAlg {k : Type*} [Field k] [CharP k 2] {q : k} (hq : q ≠ 1) :
    ¬ Nonempty (HeckeAlgebra 3 k q ≃ₐ[k] MonoidAlgebra k S3) := by
  rintro ⟨e⟩
  obtain ⟨c, d, hcd⟩ := distinctCharacters hq
  have he := permCharacter_unique (c.comp e.symm.toAlgHom) (d.comp e.symm.toAlgHom)
  apply hcd
  apply AlgHom.ext
  intro x
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply] using
    AlgHom.congr_fun he (e x)

theorem OMA.solution : type_of% @OMA.S_mo_157268.main := by
  refine ⟨rankThreeOne, rankTwo, primeParameter, ?_, finiteFieldWitness⟩
  intro k _ _ q _ hq
  refine ⟨distinctCharacters hq, permCharacter_unique, ?_, notPermAlg hq⟩
  intro ℓ m hprime h2
  rw [primePowerCast ℓ m hprime h2]
  rintro ⟨e⟩
  obtain ⟨e₁⟩ := rankThreeOne k
  exact notPermAlg hq ⟨e.trans e₁⟩
