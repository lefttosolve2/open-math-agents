import OMAStatements.S_mo_481805
import Mathlib

/-!
The product of the matrix rings of sizes 4^j over ZMod 3 is taken modulo
sequences of finite support. Taking four-by-four matrices shifts the product
one coordinate, preserving the quotient.

To distinguish doubling, use the existence of a commutative idempotent corner
and three trace-equal products adding up to its complement. This is a ring
property. In a finite matrix ring, the trace of a commutative idempotent corner
is zero or one. The three other traces cancel in characteristic three, so the
property is impossible when the matrix size is two modulo three.
-/

open Filter
open scoped Topology

namespace OMA.ReducedMatrix

noncomputable section

variable (R S : ℕ → Type) [∀ j, Ring (R j)] [∀ j, Ring (S j)]

/-- Sequences that vanish beyond a finite initial segment. -/
def vanishing : Ideal (∀ j, R j) where
  carrier := {x | ∀ᶠ j in atTop, x j = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' hx hy := (hx.and hy).mono fun _ h => by simp [h.1, h.2]
  smul_mem' r _ hx := hx.mono fun j hj => by
    change r j * _ = 0
    rw [hj, mul_zero]

instance : (vanishing R).IsTwoSided where
  mul_mem_of_left {x} y hx := by
    change ∀ᶠ j in atTop, x j * y j = 0
    exact (show ∀ᶠ j in atTop, x j = 0 from hx).mono fun j hj => by rw [hj, zero_mul]

/-- The product of the coordinate rings modulo sequences of finite support. -/
abbrev Reduced := (∀ j, R j) ⧸ vanishing R

def ofSequence : (∀ j, R j) →+* Reduced R := Ideal.Quotient.mk (vanishing R)

theorem ofSequence_surjective : Function.Surjective (ofSequence R) :=
  Ideal.Quotient.mk_surjective

theorem ofSequence_eq_iff (x y : ∀ j, R j) :
    ofSequence R x = ofSequence R y ↔ ∀ᶠ j in atTop, x j = y j := by
  rw [ofSequence, Ideal.Quotient.eq]
  exact ⟨fun h => h.mono fun j hj => sub_eq_zero.mp hj,
    fun h => h.mono fun j hj => sub_eq_zero.mpr hj⟩

variable {K : Type} [CommRing K] [∀ j, Algebra K (R j)] [∀ j, Algebra K (S j)]

private def ofSequenceAlg : (∀ j, R j) →ₐ[K] Reduced R :=
  Ideal.Quotient.mkₐ K (vanishing R)

private def descend {B : Type} [Ring B] [Algebra K B] (f : (∀ j, R j) →ₐ[K] B)
    (h : ∀ x y : (∀ j, R j), (∀ᶠ j in atTop, x j = y j) → f x = f y) :
    Reduced R →ₐ[K] B :=
  Ideal.Quotient.liftₐ (vanishing R) f fun x hx => (h x 0 hx).trans f.map_zero

private theorem descend_ofSequence {B : Type} [Ring B] [Algebra K B]
    (f : (∀ j, R j) →ₐ[K] B)
    (h : ∀ x y : (∀ j, R j), (∀ᶠ j in atTop, x j = y j) → f x = f y)
    (x : ∀ j, R j) :
    descend R f h (ofSequence R x) = f x := rfl

/-- An algebra equivalence in every coordinate induces a reduced-product equivalence. -/
def mapReduced (e : ∀ j, R j ≃ₐ[K] S j) : Reduced R ≃ₐ[K] Reduced S := by
  let applyEach : (∀ j, R j) →ₐ[K] (∀ j, S j) :=
    { toFun := fun x j => e j (x j)
      map_zero' := funext fun j => (e j).map_zero
      map_one' := funext fun j => (e j).map_one
      map_add' := fun x y => funext fun j => (e j).map_add (x j) (y j)
      map_mul' := fun x y => funext fun j => (e j).map_mul (x j) (y j)
      commutes' := fun a => funext fun j => (e j).commutes a }
  let f := (ofSequenceAlg S).comp applyEach
  have wellDefined (x y : ∀ j, R j)
      (h : ∀ᶠ j in atTop, x j = y j) : f x = f y :=
    (ofSequence_eq_iff S _ _).2 (h.mono fun j hj => congrArg (e j) hj)
  refine AlgEquiv.ofBijective (descend R f wellDefined) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := ofSequence_surjective R x
    obtain ⟨y, rfl⟩ := ofSequence_surjective R y
    simp only [descend_ofSequence] at h
    exact (ofSequence_eq_iff R _ _).2
      (((ofSequence_eq_iff S _ _).1 h).mono fun j hj => (e j).injective hj)
  · intro y
    obtain ⟨y, rfl⟩ := ofSequence_surjective S y
    refine ⟨ofSequence R (fun j => (e j).symm (y j)), ?_⟩
    rw [descend_ofSequence]
    exact congrArg (ofSequence S) (funext fun j => (e j).apply_symm_apply _)

/-- Deleting the first coordinate does not change the reduced product. -/
def shiftReduced : Reduced R ≃ₐ[K] Reduced (fun j => R (j + 1)) := by
  let dropFirst : (∀ j, R j) →ₐ[K] (∀ j, R (j + 1)) :=
    { toFun := fun x j => x (j + 1)
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let f := (ofSequenceAlg (fun j => R (j + 1))).comp dropFirst
  have wellDefined (x y : ∀ j, R j)
      (h : ∀ᶠ j in atTop, x j = y j) : f x = f y := by
    apply (ofSequence_eq_iff _ _ _).2
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact eventually_atTop.2 ⟨N, fun j hj => hN (j + 1) (by omega)⟩
  refine AlgEquiv.ofBijective (descend R f wellDefined) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := ofSequence_surjective R x
    obtain ⟨y, rfl⟩ := ofSequence_surjective R y
    simp only [descend_ofSequence] at h
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((ofSequence_eq_iff _ _ _).1 h)
    apply (ofSequence_eq_iff R _ _).2
    refine eventually_atTop.2 ⟨N + 1, ?_⟩
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact hN j (by omega)
  · intro y
    obtain ⟨y, rfl⟩ := ofSequence_surjective (fun j => R (j + 1)) y
    let x : ∀ j, R j := fun j => match j with
      | 0 => 0
      | j + 1 => y j
    exact ⟨ofSequence R x, rfl⟩

private def matrixEntries (m : ℕ) :
    (∀ j, Matrix (Fin m) (Fin m) (R j)) →ₐ[K] Matrix (Fin m) (Fin m) (Reduced R) where
  toFun x := Matrix.of fun i k => ofSequence R (fun j => x j i k)
  map_zero' := by ext i k; exact (ofSequence R).map_zero
  map_one' := by
    ext i k
    by_cases h : i = k <;> simp [Matrix.one_apply, h, ← Pi.one_def, ← Pi.zero_def]
  map_add' x y := by
    ext i k
    exact (ofSequence R).map_add (fun j => x j i k) (fun j => y j i k)
  map_mul' x y := by
    ext i k
    simp only [Matrix.of_apply, Pi.mul_apply, Matrix.mul_apply, ← (ofSequence R).map_mul,
      ← map_sum]
    congr 1
    funext j
    simp
  commutes' a := by
    ext i k
    by_cases h : i = k
    · subst k
      have hdiag (j : ℕ) :
          (algebraMap K (∀ j, Matrix (Fin m) (Fin m) (R j)) a) j i i =
            algebraMap K (R j) a := by
        change (algebraMap K (Matrix (Fin m) (Fin m) (R j)) a) i i = _
        simp [Matrix.algebraMap_matrix_apply]
      simp only [Matrix.of_apply, hdiag, Matrix.algebraMap_matrix_apply]
      exact (ofSequenceAlg R).commutes a
    · simp [Matrix.algebraMap_matrix_apply, h, ← Pi.zero_def]

/-- A fixed finite matrix size can be taken inside the reduced product. -/
def matrixReduced (m : ℕ) :
    Reduced (fun j => Matrix (Fin m) (Fin m) (R j)) ≃ₐ[K]
      Matrix (Fin m) (Fin m) (Reduced R) := by
  let f := matrixEntries (K := K) R m
  have wellDefined (x y : ∀ j, Matrix (Fin m) (Fin m) (R j))
      (h : ∀ᶠ j in atTop, x j = y j) : f x = f y := by
    ext i k
    exact (ofSequence_eq_iff R _ _).2 (h.mono fun j hj => congrFun (congrFun hj i) k)
  refine AlgEquiv.ofBijective (descend _ f wellDefined) ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := ofSequence_surjective _ x
    obtain ⟨y, rfl⟩ := ofSequence_surjective _ y
    simp only [descend_ofSequence] at h
    have he (i k : Fin m) : ∀ᶠ j in atTop, x j i k = y j i k :=
      (ofSequence_eq_iff R _ _).1 (congrFun (congrFun h i) k)
    apply (ofSequence_eq_iff _ _ _).2
    exact (eventually_all.2 fun i => eventually_all.2 (he i)).mono
      fun _ hj => Matrix.ext hj
  · intro x
    choose rep hrep using fun i k => ofSequence_surjective R (x i k)
    refine ⟨ofSequence _ (fun j => Matrix.of fun i k => rep i k j), ?_⟩
    rw [descend_ofSequence]
    exact Matrix.ext hrep

abbrev Square (K : Type) (d : ℕ → ℕ) (j : ℕ) :=
  Matrix (Fin (d j)) (Fin (d j)) K

def flattenReduced (m : ℕ) (d : ℕ → ℕ) :
    Matrix (Fin m) (Fin m) (Reduced (Square K d)) ≃ₐ[K]
      Reduced (Square K (fun j => m * d j)) :=
  ((matrixReduced (Square K d) m).symm).trans
    (mapReduced _ _ fun j => (Matrix.compAlgEquiv (Fin m) (Fin (d j)) K K).trans
      (Matrix.reindexAlgEquiv K K finProdFinEquiv))

def stableFour :
    Reduced (Square K (fun j => 4 ^ j)) ≃ₐ[K]
      Matrix (Fin 4) (Fin 4) (Reduced (Square K (fun j => 4 ^ j))) := by
  let reindex (j : ℕ) : Square K (fun j => 4 ^ (j + 1)) j ≃ₐ[K]
      Square K (fun j => 4 * 4 ^ j) j :=
    Matrix.reindexAlgEquiv K K (finCongr (pow_succ' (4 : ℕ) j))
  exact (shiftReduced (K := K) (Square K (fun j => 4 ^ j))).trans
    ((mapReduced _ _ reindex).trans (flattenReduced (K := K) 4 (fun j => 4 ^ j)).symm)

end

end OMA.ReducedMatrix

namespace OMA.ReducedMatrix

open Matrix

def CornerComm {R : Type*} [Semiring R] (e : R) : Prop :=
  ∀ a b : R, (e * a * e) * (e * b * e) = (e * b * e) * (e * a * e)

def HasCornerSplit (R : Type*) [Semiring R] : Prop :=
  ∃ e u v w z : R, e * e = e ∧ CornerComm e ∧
    e + u * v + v * u + w * z = 1 ∧ v * u = z * w

theorem hasCornerSplit_of_equiv {R S : Type*} [Semiring R] [Semiring S]
    (f : R ≃+* S) (h : HasCornerSplit R) : HasCornerSplit S := by
  obtain ⟨e, u, v, w, z, he, hc, hh, hlast⟩ := h
  refine ⟨f e, f u, f v, f w, f z, ?_, ?_, ?_, ?_⟩
  · simpa only [map_mul] using congrArg f he
  · intro a b
    obtain ⟨a, rfl⟩ := f.surjective a
    obtain ⟨b, rfl⟩ := f.surjective b
    simpa only [map_mul] using congrArg f (hc a b)
  · simpa only [map_mul, map_add, map_one] using congrArg f hh
  · simpa only [map_mul] using congrArg f hlast

private theorem sandwich_apply {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (a b : Matrix ι ι K) (i j : ι) (c : K) (k l : ι) :
    (a * single i j c * b) k l = a k i * c * b j l := by
  rw [mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [single_mul_apply_same]
    ring
  · intro i' _ hi'
    rw [single_mul_apply_of_ne _ _ _ _ _ hi', mul_zero]
  · simp

theorem trace_zero_or_one_of_corner {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {e : Matrix ι ι K} (he : e * e = e) (hc : CornerComm e) :
    trace e = 0 ∨ trace e = 1 := by
  by_cases hz : e = 0
  · exact Or.inl (by simp [hz])
  obtain ⟨i, j, hij⟩ : ∃ i j : ι, e i j ≠ 0 := by
    by_contra! hn
    exact hz (Matrix.ext hn)
  let s : Matrix ι ι K := single j i (e i j)⁻¹
  let p := e * s * e
  have hep : e * p = p := by
    dsimp [p]
    rw [← mul_assoc, ← mul_assoc, he]
  have hpe : p * e = p := by
    dsimp [p]
    rw [mul_assoc (e * s), he]
  have hpj (k : ι) : p k j = e k j := by
    dsimp [p, s]
    rw [sandwich_apply, mul_assoc, inv_mul_cancel₀ hij, mul_one]
  have hpp : p * p = p := by
    change p * (e * s * e) = p
    rw [← mul_assoc, ← mul_assoc, hpe]
    ext k l
    change (p * single j i (e i j)⁻¹ * e) k l =
      (e * single j i (e i j)⁻¹ * e) k l
    rw [sandwich_apply, sandwich_apply, hpj]
  have hpe' : e = p := by
    by_contra hne
    let q := e - p
    obtain ⟨k, l, hkl⟩ : ∃ k l : ι, q k l ≠ 0 := by
      by_contra! hn
      exact hne (sub_eq_zero.mp (Matrix.ext hn))
    have hqe : q * e = q := by simp [q, sub_mul, he, hpe]
    have hqp : q * p = 0 := by simp [q, sub_mul, hep, hpp]
    let a := e * single j k (1 : K) * q
    have hea : e * a = a := by dsimp [a]; rw [← mul_assoc, ← mul_assoc, he]
    have hae : a * e = a := by dsimp [a]; rw [mul_assoc (e * _), hqe]
    have hap : a * p = 0 := by dsimp [a]; rw [mul_assoc (e * _), hqp, mul_zero]
    have hpa : p * a = a := by
      dsimp [a]
      rw [← mul_assoc, ← mul_assoc, hpe]
      ext x y
      rw [sandwich_apply, sandwich_apply, hpj]
    have h := hc p a
    rw [hep, hpe, hea, hae, hpa, hap] at h
    have hzero := congrArg (fun b : Matrix ι ι K => b i l) h
    change (e * single j k (1 : K) * q) i l = 0 at hzero
    rw [sandwich_apply, mul_one] at hzero
    exact (mul_ne_zero hij hkl) hzero
  right
  calc
    trace e = trace p := congrArg trace hpe'
    _ = trace (s * e) := by
      dsimp [p]
      rw [trace_mul_comm, ← mul_assoc, he, trace_mul_comm]
    _ = 1 := by
      dsimp [s]
      rw [trace_single_mul, smul_eq_mul, inv_mul_cancel₀ hij]

theorem trace_one_eq_of_corner_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e u v w z : Matrix ι ι (ZMod 3)}
    (hs : e + u * v + v * u + w * z = 1) (hs' : v * u = z * w) :
    trace (1 : Matrix ι ι (ZMod 3)) = trace e := by
  have ht := congrArg trace hs
  simp only [trace_add] at ht
  have h₁ : trace (u * v) = trace (v * u) := trace_mul_comm _ _
  have h₂ : trace (w * z) = trace (v * u) := (trace_mul_comm _ _).trans (congrArg trace hs').symm
  rw [h₁, h₂] at ht
  calc
    trace (1 : Matrix ι ι (ZMod 3)) = trace e + (3 : ZMod 3) * trace (v * u) := by
      rw [← ht]
      ring
    _ = trace e := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]

theorem not_hasCornerSplit_of_card_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (htwo : (Fintype.card ι : ZMod 3) = 2) :
    ¬ HasCornerSplit (Matrix ι ι (ZMod 3)) := by
  rintro ⟨e, u, v, w, z, he, hc, hs, hs'⟩
  have ht := trace_one_eq_of_corner_split hs hs'
  rw [trace_one] at ht
  rw [htwo] at ht
  rcases trace_zero_or_one_of_corner he hc with h | h
  · exact (by decide : (2 : ZMod 3) ≠ 0) (ht.trans h)
  · exact (by decide : (2 : ZMod 3) ≠ 1) (ht.trans h)

private noncomputable def copyUnits {K ι : Type*} [Field K] [DecidableEq ι]
    {m : ℕ} (a b : Fin m → ι) : Matrix ι ι K :=
  ∑ r : Fin m, single (a r) (b r) 1

private theorem copyUnits_mul {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {m : ℕ} (a b c : Fin m → ι) (hb : Function.Injective b) :
    copyUnits (K := K) a b * copyUnits b c = copyUnits a c := by
  simp only [copyUnits, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact @Matrix.single_mul_single_of_ne ι ι ι K _ _ _ _ _
      1 (a j) (b j) (b i) (c i) (fun h => hj (hb h)) 1
  · simp

private theorem single_corner {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (i : ι) : CornerComm (single i i (1 : K)) := by
  intro a b
  rw [single_mul_mul_single, single_mul_mul_single]
  simp [single_mul_single_same, mul_comm (a i i) (b i i)]

theorem hasCornerSplit_three_add_one {K : Type*} [Field K] (m : ℕ) :
    HasCornerSplit (Matrix (Fin (1 + 3 * m)) (Fin (1 + 3 * m)) K) := by
  let ι := Unit ⊕ (Fin 3 × Fin m)
  let q : ι := Sum.inl ()
  let a (i : Fin 3) (r : Fin m) : ι := Sum.inr (i, r)
  have ha (i : Fin 3) : Function.Injective (a i) := fun x y h =>
    congrArg Prod.snd (Sum.inr.inj h)
  have hcard : Fintype.card ι = 1 + 3 * m := by simp [ι]
  let eqv : ι ≃ Fin (1 + 3 * m) := (Fintype.equivFin ι).trans (finCongr hcard)
  apply hasCornerSplit_of_equiv (Matrix.reindexRingEquiv K eqv)
  have he : (single q q (1 : K)) * single q q 1 = single q q 1 := by simp
  refine ⟨single q q 1, copyUnits (a 0) (a 1), copyUnits (a 1) (a 0),
    copyUnits (a 2) (a 1), copyUnits (a 1) (a 2), he, single_corner q, ?_, ?_⟩
  · rw [copyUnits_mul _ _ _ (ha 1), copyUnits_mul _ _ _ (ha 0),
      copyUnits_mul _ _ _ (ha 1), ← sum_single_one]
    change _ = ∑ i : Unit ⊕ (Fin 3 × Fin m), single i i (1 : K)
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_unique,
      copyUnits, a, q]
    abel
  · rw [copyUnits_mul _ _ _ (ha 0), copyUnits_mul _ _ _ (ha 2)]

end OMA.ReducedMatrix

namespace OMA.ReducedMatrix

open Filter

theorem hasCornerSplit_reduced_of_forall (R : ℕ → Type) [∀ j, Ring (R j)]
    (h : ∀ j, HasCornerSplit (R j)) : HasCornerSplit (Reduced R) := by
  choose e u v w z he hc hs hh using h
  refine ⟨ofSequence R e, ofSequence R u, ofSequence R v, ofSequence R w, ofSequence R z,
    ?_, ?_, ?_, ?_⟩
  · rw [← map_mul]
    exact (ofSequence_eq_iff R _ _).2 (Eventually.of_forall he)
  · intro a b
    obtain ⟨a, rfl⟩ := ofSequence_surjective R a
    obtain ⟨b, rfl⟩ := ofSequence_surjective R b
    simp only [← map_mul]
    exact (ofSequence_eq_iff R _ _).2 (Eventually.of_forall fun j => hc j (a j) (b j))
  · simp only [← map_mul, ← map_add, ← map_one (ofSequence R)]
    exact (ofSequence_eq_iff R _ _).2 (Eventually.of_forall hs)
  · simp only [← map_mul]
    exact (ofSequence_eq_iff R _ _).2 (Eventually.of_forall hh)

theorem eventually_hasCornerSplit_of_reduced (R : ℕ → Type) [∀ j, Ring (R j)]
    (h : HasCornerSplit (Reduced R)) : ∀ᶠ j in atTop, HasCornerSplit (R j) := by
  classical
  obtain ⟨e, u, v, w, z, he, hc, hs, hh⟩ := h
  obtain ⟨e, rfl⟩ := ofSequence_surjective R e
  obtain ⟨u, rfl⟩ := ofSequence_surjective R u
  obtain ⟨v, rfl⟩ := ofSequence_surjective R v
  obtain ⟨w, rfl⟩ := ofSequence_surjective R w
  obtain ⟨z, rfl⟩ := ofSequence_surjective R z
  simp only [← map_mul, ← map_add, ← map_one (ofSequence R), ofSequence_eq_iff] at he hs hh
  have test (j : ℕ) : ∃ a b : R j,
      ((e j * a * e j) * (e j * b * e j) = (e j * b * e j) * (e j * a * e j)) →
        CornerComm (e j) := by
    by_cases hj : CornerComm (e j)
    · exact ⟨0, 0, fun _ => hj⟩
    · unfold CornerComm at hj
      push Not at hj
      obtain ⟨a, b, hab⟩ := hj
      exact ⟨a, b, fun heq => (hab heq).elim⟩
  choose a b hab using test
  have hc' := hc (ofSequence R a) (ofSequence R b)
  simp only [← map_mul, ofSequence_eq_iff] at hc'
  filter_upwards [he, hc', hs, hh] with j hj htest hsum hlast
  exact ⟨e j, u j, v j, w j, z j, hj, hab j htest, hsum, hlast⟩

theorem four_pow_cornerSplit (j : ℕ) :
    HasCornerSplit (Square (ZMod 3) (fun k => 4 ^ k) j) := by
  change HasCornerSplit (Matrix (Fin (4 ^ j)) (Fin (4 ^ j)) (ZMod 3))
  have h : ∃ m : ℕ, 4 ^ j = 1 + 3 * m := by
    induction j with
    | zero => exact ⟨0, by decide⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨4 * m + 1, by rw [pow_succ, hm]; omega⟩
  obtain ⟨m, hm⟩ := h
  rw [hm]
  exact hasCornerSplit_three_add_one m

theorem two_mul_four_pow_noCornerSplit (j : ℕ) :
    ¬ HasCornerSplit (Square (ZMod 3) (fun k => 2 * 4 ^ k) j) := by
  apply not_hasCornerSplit_of_card_two
  norm_num only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 : ZMod 3) = 1 by decide, one_pow, mul_one]

theorem four_pow_reduced_cornerSplit :
    HasCornerSplit (Reduced (Square (ZMod 3) (fun j => 4 ^ j))) :=
  hasCornerSplit_reduced_of_forall _ four_pow_cornerSplit

theorem two_mul_four_pow_reduced_noCornerSplit :
    ¬ HasCornerSplit (Reduced (Square (ZMod 3) (fun j => 2 * 4 ^ j))) := by
  intro h
  obtain ⟨j, hj⟩ := (eventually_hasCornerSplit_of_reduced _ h).exists
  exact two_mul_four_pow_noCornerSplit j hj

end OMA.ReducedMatrix

open OMA.ReducedMatrix

theorem OMA.solution : type_of% @OMA.S_mo_481805.main := by
  let K := ZMod 3
  let A := Reduced (Square K (fun j => 4 ^ j))
  refine ⟨2, K, A, inferInstance, inferInstance, inferInstance, by decide, ?_, ?_⟩
  · exact ⟨stableFour (K := K)⟩
  · refine ⟨fun f => ?_⟩
    let double := flattenReduced (K := K) 2 (fun j => 4 ^ j)
    exact two_mul_four_pow_reduced_noCornerSplit
      (hasCornerSplit_of_equiv (f.trans double).toRingEquiv four_pow_reduced_cornerSplit)

