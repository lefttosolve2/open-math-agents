import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# "Generalized theory of polynomials" for a given commutative Lawvere Theory

Source: https://mathoverflow.net/questions/212081

For a commutative ring (or commutative rig, i.e. commutative semiring) `R`, let `T^lin_R` be the
commutative Lawvere theory whose `n`-ary operations are formal `R`-linear combinations
`sum_{i=1}^n a_i X_i` (with `0` as the sole nullary operation), and let `T^poly_R` be the Lawvere
theory whose `n`-ary operations are polynomials in `n` variables with coefficients in `R`.

1. Is there a functor from commutative Lawvere theories to general Lawvere theories mapping
   `T^lin_R` to `T^poly_R` for every commutative ring (or even better, commutative rig) `R`?
2. Can such a functor be viewed as part of an adjunction (as a left adjoint or a right adjoint)?

The first question has an affirmative answer (naturally in all commutative rig homomorphisms, and
hence in all commutative ring homomorphisms), while the second has a negative answer (no functor
sending `T^lin_R` to `T^poly_R` up to isomorphism for every commutative ring `R`, and a fortiori
for every commutative rig `R`, is either a left adjoint or a right adjoint).
-/

namespace OMA.S_mo_212081

open CategoryTheory

universe u

/-- Object type of a single-sorted Lawvere theory in universe `u`, indexed over finite arities. -/
abbrev Arity : Type u := ULift.{u} ℕ

/-- A Lawvere theory in universe `u`: a small category on finite arities `n : ℕ` together with
distinguished projections `proj n i : n ⟶ 1` exhibiting each `n` as the `n`-th power of `1`. -/
structure LawvereTheory : Type (u + 1) where
  cat : SmallCategory Arity.{u}
  proj : ∀ (n : ℕ), Fin n → cat.Hom ⟨n⟩ ⟨1⟩
  proj_one : proj 1 0 = cat.id ⟨1⟩
  isProduct : ∀ (m n : ℕ) (f : Fin n → cat.Hom ⟨m⟩ ⟨1⟩),
    ∃! g : cat.Hom ⟨m⟩ ⟨n⟩, ∀ i : Fin n, cat.comp g (proj n i) = f i

/-- Shorthand for morphisms from arity `m` to arity `n` in a Lawvere theory `T`. -/
abbrev LawvereTheory.HomArity (T : LawvereTheory.{u}) (m n : ℕ) : Type u :=
  T.cat.Hom ⟨m⟩ ⟨n⟩

/-- Tupling of an `n`-tuple of `m`-ary operations into a morphism `m ⟶ n` in `T`. -/
noncomputable def LawvereTheory.tuple (T : LawvereTheory.{u}) {m n : ℕ}
    (f : Fin n → T.HomArity m 1) : T.HomArity m n :=
  Classical.choose (T.isProduct m n f)

/-- A Lawvere theory `T` is commutative if every `m`-ary operation commutes with every `n`-ary
operation on an `m × n` matrix of variables. -/
def LawvereTheory.IsCommutative (T : LawvereTheory.{u}) : Prop :=
  ∀ (m n : ℕ) (f : T.HomArity m 1) (g : T.HomArity n 1),
    T.cat.comp
      (T.tuple (fun i : Fin m =>
        T.cat.comp (T.tuple (fun j : Fin n => T.proj (m * n) (finProdFinEquiv (i, j)))) g)) f =
    T.cat.comp
      (T.tuple (fun j : Fin n =>
        T.cat.comp (T.tuple (fun i : Fin m => T.proj (m * n) (finProdFinEquiv (i, j)))) f)) g

/-- A morphism of Lawvere theories: an identity-on-objects functor preserving all distinguished
product projections (and therefore preserving all finite products). -/
structure LawvereTheory.Morphism (T S : LawvereTheory.{u}) : Type u where
  map : ∀ {m n : ℕ}, T.HomArity m n → S.HomArity m n
  map_id : ∀ (n : ℕ), map (T.cat.id ⟨n⟩) = S.cat.id ⟨n⟩
  map_comp : ∀ {l m n : ℕ} (f : T.HomArity l m) (g : T.HomArity m n),
    map (T.cat.comp f g) = S.cat.comp (map f) (map g)
  map_proj : ∀ (n : ℕ) (i : Fin n), map (T.proj n i) = S.proj n i

instance : Category.{u} LawvereTheory.{u} where
  Hom T S := T.Morphism S
  id _ :=
    { map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_proj := fun _ _ => rfl }
  comp F G :=
    { map := fun f => G.map (F.map f)
      map_id := fun n => Eq.trans (congrArg G.map (F.map_id n)) (G.map_id n)
      map_comp := fun f g => Eq.trans (congrArg G.map (F.map_comp f g)) (G.map_comp _ _)
      map_proj := fun n i => Eq.trans (congrArg G.map (F.map_proj n i)) (G.map_proj n i) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The full subcategory of commutative Lawvere theories in universe `u`. -/
structure CommLawvereTheory : Type (u + 1) where
  toLawvereTheory : LawvereTheory.{u}
  isComm : toLawvereTheory.IsCommutative

instance : Category.{u} CommLawvereTheory.{u} where
  Hom T S := T.toLawvereTheory.Morphism S.toLawvereTheory
  id T := 𝟙 T.toLawvereTheory
  comp F G := @CategoryStruct.comp LawvereTheory.{u} _ _ _ _ F G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The category of commutative semirings (commutative rigs) in universe `u`. -/
structure CommRig : Type (u + 1) where
  carrier : Type u
  [str : CommSemiring carrier]

instance (R : CommRig.{u}) : CommSemiring R.carrier := R.str

instance : Category.{u} CommRig.{u} where
  Hom R S := R.carrier →+* S.carrier
  id R := RingHom.id R.carrier
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The category of commutative rings in universe `u`. -/
structure CommRng : Type (u + 1) where
  carrier : Type u
  [str : CommRing carrier]

instance (R : CommRng.{u}) : CommRing R.carrier := R.str

instance : Category.{u} CommRng.{u} where
  Hom R S := R.carrier →+* S.carrier
  id R := RingHom.id R.carrier
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The Lawvere theory `T^lin_R` of formal `R`-linear combinations `sum_{i=1}^m a_i X_i` for a
commutative semiring (rig) `R`. -/
def linearLawvereTheory (R : Type u) [CommSemiring R] : LawvereTheory.{u} where
  cat :=
    { Hom := fun m n => Fin n.down → Fin m.down → R
      id := fun _ j i => if j = i then 1 else 0
      comp := fun {_ m _} f g k i => Finset.univ.sum fun j : Fin m.down => g k j * f j i
      id_comp := fun g => funext fun k => funext fun i =>
        Eq.trans
          (Finset.sum_congr rfl fun j _ =>
            if h : j = i then
              Eq.trans (congrArg (g k j * ·) (if_pos h))
                (Eq.trans (mul_one (g k j)) (if_pos h).symm)
            else
              Eq.trans (congrArg (g k j * ·) (if_neg h))
                (Eq.trans (mul_zero (g k j)) (if_neg h).symm))
          (Eq.trans (Finset.sum_ite_eq' Finset.univ i (g k)) (if_pos (Finset.mem_univ i)))
      comp_id := fun f => funext fun k => funext fun i =>
        Eq.trans
          (Finset.sum_congr rfl fun j _ =>
            if h : k = j then
              Eq.trans (congrArg (· * f j i) (if_pos h))
                (Eq.trans (one_mul (f j i)) (if_pos h).symm)
            else
              Eq.trans (congrArg (· * f j i) (if_neg h))
                (Eq.trans (zero_mul (f j i)) (if_neg h).symm))
          (Eq.trans (Finset.sum_ite_eq Finset.univ k (fun j => f j i))
            (if_pos (Finset.mem_univ k)))
      assoc := fun {_ l m _} f g h => funext fun r => funext fun i =>
        Eq.trans
          (Finset.sum_congr rfl fun q _ =>
            Eq.trans
              (Finset.mul_sum Finset.univ (fun p : Fin l.down => g q p * f p i) (h r q))
              (Finset.sum_congr rfl fun p _ => (mul_assoc (h r q) (g q p) (f p i)).symm))
          (Eq.trans Finset.sum_comm
            (Finset.sum_congr rfl fun p _ =>
              (Finset.sum_mul Finset.univ (fun q : Fin m.down => h r q * g q p) (f p i)).symm)) }
  proj _ i _ j := if i = j then 1 else 0
  proj_one := funext fun (a : Fin 1) => funext fun (b : Fin 1) =>
    Eq.trans (if_pos (Subsingleton.elim 0 b)) (if_pos (Subsingleton.elim a b)).symm
  isProduct _ n f :=
    have hfac : ∀ i : Fin n,
        (fun (d : Fin 1) j => Finset.univ.sum fun k : Fin n =>
          (if i = k then (1 : R) else 0) * f k 0 j) = f i :=
      fun i => funext fun d => funext fun j =>
        Eq.trans
          (Eq.trans
            (Finset.sum_congr rfl fun k _ =>
              if h : i = k then
                Eq.trans (congrArg (· * f k 0 j) (if_pos h))
                  (Eq.trans (one_mul (f k 0 j)) (if_pos h).symm)
              else
                Eq.trans (congrArg (· * f k 0 j) (if_neg h))
                  (Eq.trans (zero_mul (f k 0 j)) (if_neg h).symm))
            (Eq.trans (Finset.sum_ite_eq Finset.univ i (fun k => f k 0 j))
              (if_pos (Finset.mem_univ i))))
          (congrArg (fun d' : Fin 1 => f i d' j) (Subsingleton.elim 0 d))
    ⟨fun k j => f k 0 j, hfac, fun g hg => funext fun i => funext fun j =>
      Eq.trans
        (Eq.symm
          (Eq.trans
            (Finset.sum_congr rfl fun k _ =>
              if h : i = k then
                Eq.trans (congrArg (· * g k j) (if_pos h))
                  (Eq.trans (one_mul (g k j)) (if_pos h).symm)
              else
                Eq.trans (congrArg (· * g k j) (if_neg h))
                  (Eq.trans (zero_mul (g k j)) (if_neg h).symm))
            (Eq.trans (Finset.sum_ite_eq Finset.univ i (fun k => g k j))
              (if_pos (Finset.mem_univ i)))))
        (congrFun (congrFun (hg i) 0) j)⟩

/-- The commutative Lawvere theory `T^lin_R` associated to a commutative semiring (rig) `R`. -/
def commLinearTheory (R : Type u) [CommSemiring R] : CommLawvereTheory.{u} where
  toLawvereTheory := linearLawvereTheory R
  isComm :=
    let T := linearLawvereTheory R
    have hite : ∀ {k : ℕ} (i : Fin k) (a : Fin k → R),
        (Finset.univ.sum fun j : Fin k => if j = i then a j else 0) = a i :=
      fun i a => Eq.trans (Finset.sum_ite_eq' Finset.univ i a) (if_pos (Finset.mem_univ i))
    have htup : ∀ {a b : ℕ} (f : Fin b → Fin 1 → Fin a → R),
        (T.tuple f : Fin b → Fin a → R) = fun k j => f k 0 j :=
      fun {a b} f =>
        let hs := Classical.choose_spec (T.isProduct a b f)
        Eq.trans (hs.2 (T.tuple f) hs.1)
          (hs.2 (fun k j => f k 0 j) fun i => funext fun d => funext fun j =>
            Eq.trans
              (Eq.trans
                (Finset.sum_congr rfl fun k _ =>
                  if h : i = k then
                    Eq.trans (congrArg (· * f k 0 j) (if_pos h))
                      (Eq.trans (one_mul (f k 0 j)) (if_pos h).symm)
                  else
                    Eq.trans (congrArg (· * f k 0 j) (if_neg h))
                      (Eq.trans (zero_mul (f k 0 j)) (if_neg h).symm))
                (Eq.trans (Finset.sum_ite_eq Finset.univ i (fun k => f k 0 j))
                  (if_pos (Finset.mem_univ i))))
              (congrArg (fun d' : Fin 1 => f i d' j) (Subsingleton.elim 0 d))).symm
    fun m n (f : Fin 1 → Fin m → R) (g : Fin 1 → Fin n → R) =>
      have hsum : ∀ {k : ℕ} (a : Fin k → R) (idx : Fin k) (p : Fin (m * n))
          (e : Fin k → Fin (m * n)), (∀ s, e s = p ↔ s = idx) →
          (Finset.univ.sum fun s : Fin k => a s * if e s = p then (1 : R) else 0) = a idx :=
        fun a idx _ _ he =>
          Eq.trans
            (Finset.sum_congr rfl fun s _ =>
              if hs : s = idx then
                Eq.trans (congrArg (a s * ·) (if_pos ((he s).mpr hs)))
                  (Eq.trans (mul_one (a s)) (if_pos hs).symm)
              else
                Eq.trans (congrArg (a s * ·) (if_neg (mt (he s).mp hs)))
                  (Eq.trans (mul_zero (a s)) (if_neg hs).symm))
            (hite idx a)
      let row : Fin m → Fin 1 → Fin (m * n) → R := fun i =>
        T.cat.comp (T.tuple (fun j : Fin n => T.proj (m * n) (finProdFinEquiv (i, j)))) g
      let col : Fin n → Fin 1 → Fin (m * n) → R := fun j =>
        T.cat.comp (T.tuple (fun i : Fin m => T.proj (m * n) (finProdFinEquiv (i, j)))) f
      funext fun (d : Fin 1) => funext fun (p : Fin (m * n)) =>
        let ij := finProdFinEquiv.symm p
        have hrow_val : ∀ i : Fin m, row i 0 p = if i = ij.1 then g 0 ij.2 else 0 := fun i =>
          if hi : i = ij.1 then
            Eq.trans
              (Finset.sum_congr rfl fun j _ =>
                congrArg (g 0 j * ·) (congrFun (congrFun
                  (htup (fun j' : Fin n => T.proj (m * n) (finProdFinEquiv (i, j')))) j) p))
              (Eq.trans
                (hsum (g 0) ij.2 p (fun j => finProdFinEquiv (i, j)) fun _ =>
                  ⟨fun hp => congrArg Prod.snd (finProdFinEquiv.injective
                    (Eq.trans hp (finProdFinEquiv.apply_symm_apply p).symm)),
                   fun hs => Eq.trans (congrArg finProdFinEquiv (Prod.ext hi hs))
                    (finProdFinEquiv.apply_symm_apply p)⟩)
                (if_pos hi).symm)
          else
            Eq.trans
              (Finset.sum_eq_zero fun j _ =>
                Eq.trans
                  (congrArg (g 0 j * ·)
                    (Eq.trans (congrFun (congrFun
                        (htup (fun j' : Fin n => T.proj (m * n) (finProdFinEquiv (i, j')))) j) p)
                      (if_neg fun hp => hi (congrArg Prod.fst (finProdFinEquiv.injective
                        (Eq.trans hp (finProdFinEquiv.apply_symm_apply p).symm))))))
                  (mul_zero (g 0 j)))
              (if_neg hi).symm
        have hcol_val : ∀ j : Fin n, col j 0 p = if j = ij.2 then f 0 ij.1 else 0 := fun j =>
          if hj : j = ij.2 then
            Eq.trans
              (Finset.sum_congr rfl fun i _ =>
                congrArg (f 0 i * ·) (congrFun (congrFun
                  (htup (fun i' : Fin m => T.proj (m * n) (finProdFinEquiv (i', j)))) i) p))
              (Eq.trans
                (hsum (f 0) ij.1 p (fun i => finProdFinEquiv (i, j)) fun _ =>
                  ⟨fun hp => congrArg Prod.fst (finProdFinEquiv.injective
                    (Eq.trans hp (finProdFinEquiv.apply_symm_apply p).symm)),
                   fun hs => Eq.trans (congrArg finProdFinEquiv (Prod.ext hs hj))
                    (finProdFinEquiv.apply_symm_apply p)⟩)
                (if_pos hj).symm)
          else
            Eq.trans
              (Finset.sum_eq_zero fun i _ =>
                Eq.trans
                  (congrArg (f 0 i * ·)
                    (Eq.trans (congrFun (congrFun
                        (htup (fun i' : Fin m => T.proj (m * n) (finProdFinEquiv (i', j)))) i) p)
                      (if_neg fun hp => hj (congrArg Prod.snd (finProdFinEquiv.injective
                        (Eq.trans hp (finProdFinEquiv.apply_symm_apply p).symm))))))
                  (mul_zero (f 0 i)))
              (if_neg hj).symm
        have hL : (T.cat.comp (T.tuple row) f : Fin 1 → Fin (m * n) → R) d p =
            f d ij.1 * g 0 ij.2 :=
          Eq.trans
            (Finset.sum_congr rfl fun i _ =>
              Eq.trans
                (congrArg (f d i * ·)
                  (Eq.trans (congrFun (congrFun (htup row) i) p) (hrow_val i)))
                (if hi : i = ij.1 then
                  Eq.trans (congrArg (f d i * ·) (if_pos hi)) (if_pos hi).symm
                else
                  Eq.trans (congrArg (f d i * ·) (if_neg hi))
                    (Eq.trans (mul_zero (f d i)) (if_neg hi).symm)))
            (hite ij.1 fun i => f d i * g 0 ij.2)
        have hR : (T.cat.comp (T.tuple col) g : Fin 1 → Fin (m * n) → R) d p =
            g d ij.2 * f 0 ij.1 :=
          Eq.trans
            (Finset.sum_congr rfl fun j _ =>
              Eq.trans
                (congrArg (g d j * ·)
                  (Eq.trans (congrFun (congrFun (htup col) j) p) (hcol_val j)))
                (if hj : j = ij.2 then
                  Eq.trans (congrArg (g d j * ·) (if_pos hj)) (if_pos hj).symm
                else
                  Eq.trans (congrArg (g d j * ·) (if_neg hj))
                    (Eq.trans (mul_zero (g d j)) (if_neg hj).symm)))
            (hite ij.2 fun j => g d j * f 0 ij.1)
        have hd : d = 0 := Subsingleton.elim d 0
        Eq.trans hL
          (Eq.trans
            (Eq.trans (congrArg (fun d' => f d' ij.1 * g 0 ij.2) hd)
              (mul_comm (f 0 ij.1) (g 0 ij.2)))
            (Eq.trans (congrArg (fun d' => g d' ij.2 * f 0 ij.1) hd.symm) hR.symm))

/-- The functor `R ↦ T^lin_R` from commutative rigs to commutative Lawvere theories. -/
def rigLinearFunctor : CommRig.{u} ⥤ CommLawvereTheory.{u} where
  obj R := commLinearTheory R.carrier
  map {R S} (φ : R.carrier →+* S.carrier) :=
    LawvereTheory.Morphism.mk
      (fun {m n} (f : Fin n → Fin m → R.carrier) k i => φ (f k i))
      (fun _ => funext fun j => funext fun i =>
        if h : j = i then
          Eq.trans (congrArg φ (if_pos h)) (Eq.trans φ.map_one (if_pos h).symm)
        else
          Eq.trans (congrArg φ (if_neg h)) (Eq.trans φ.map_zero (if_neg h).symm))
      (fun f g => funext fun k => funext fun i =>
        Eq.trans (map_sum φ _ Finset.univ)
          (Finset.sum_congr rfl fun j _ => φ.map_mul (g k j) (f j i)))
      (fun _ i => funext fun _ => funext fun j =>
        if h : i = j then
          Eq.trans (congrArg φ (if_pos h)) (Eq.trans φ.map_one (if_pos h).symm)
        else
          Eq.trans (congrArg φ (if_neg h)) (Eq.trans φ.map_zero (if_neg h).symm))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `R ↦ T^lin_R` from commutative rings to commutative Lawvere theories. -/
def ringLinearFunctor : CommRng.{u} ⥤ CommLawvereTheory.{u} where
  obj R := commLinearTheory R.carrier
  map {R S} φ := rigLinearFunctor.map (X := CommRig.mk R.carrier) (Y := CommRig.mk S.carrier) φ
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Lawvere theory `T^poly_R` of multivariate polynomials over a commutative rig `R`. -/
noncomputable def polyTheory (R : Type u) [CommSemiring R] : LawvereTheory.{u} where
  cat :=
    { Hom := fun m n => Fin n.down → MvPolynomial (Fin m.down) R
      id := fun _ i => MvPolynomial.X i
      comp := fun f g k => MvPolynomial.eval₂ MvPolynomial.C f (g k)
      id_comp := fun g => funext fun k => MvPolynomial.eval₂_eta (g k)
      comp_id := fun f => funext fun k => MvPolynomial.eval₂_X MvPolynomial.C f k
      assoc := fun {k l m _} f g h => funext fun r =>
        let F : MvPolynomial (Fin l.down) R →+* MvPolynomial (Fin k.down) R :=
          MvPolynomial.eval₂Hom MvPolynomial.C f
        let G : MvPolynomial (Fin m.down) R →+* MvPolynomial (Fin l.down) R :=
          MvPolynomial.eval₂Hom MvPolynomial.C g
        let H : MvPolynomial (Fin m.down) R →+* MvPolynomial (Fin k.down) R :=
          MvPolynomial.eval₂Hom MvPolynomial.C (fun j => F (g j))
        (RingHom.congr_fun
          (MvPolynomial.ringHom_ext (f := F.comp G) (g := H)
            (fun c => Eq.trans (congrArg F (MvPolynomial.eval₂Hom_C MvPolynomial.C g c))
              (Eq.trans (MvPolynomial.eval₂Hom_C MvPolynomial.C f c)
                (MvPolynomial.eval₂Hom_C MvPolynomial.C (fun j => F (g j)) c).symm))
            (fun j => Eq.trans (congrArg F (MvPolynomial.eval₂Hom_X' MvPolynomial.C g j))
              (MvPolynomial.eval₂Hom_X' MvPolynomial.C (fun j => F (g j)) j).symm))
          (h r)).symm }
  proj := fun _ i _ => MvPolynomial.X i
  proj_one := funext fun a => congrArg MvPolynomial.X (Subsingleton.elim 0 a)
  isProduct := fun _ _ f =>
    ⟨fun k => f k 0,
     fun i => funext fun d => Eq.trans (MvPolynomial.eval₂_X MvPolynomial.C _ i)
       (congrArg (f i) (Subsingleton.elim 0 d)),
     fun g hg => funext fun i => Eq.trans (MvPolynomial.eval₂_X MvPolynomial.C g i).symm
       (congrFun (hg i) 0)⟩

/-- The functor `R ↦ T^poly_R` from commutative rigs to Lawvere theories. -/
noncomputable def rigPolyFunctor : CommRig.{u} ⥤ LawvereTheory.{u} where
  obj R := polyTheory R.carrier
  map {R S} (φ : R.carrier →+* S.carrier) :=
    LawvereTheory.Morphism.mk
      (fun {m n} (f : Fin n → MvPolynomial (Fin m) R.carrier) k => MvPolynomial.map φ (f k))
      (fun _ => funext fun i => MvPolynomial.map_X φ i)
      (fun {l m _} f g => funext fun k =>
        let M₁ : MvPolynomial (Fin l) R.carrier →+* MvPolynomial (Fin l) S.carrier :=
          MvPolynomial.map φ
        let M₂ : MvPolynomial (Fin m) R.carrier →+* MvPolynomial (Fin m) S.carrier :=
          MvPolynomial.map φ
        let E₁ : MvPolynomial (Fin m) R.carrier →+* MvPolynomial (Fin l) R.carrier :=
          MvPolynomial.eval₂Hom MvPolynomial.C f
        let E₂ : MvPolynomial (Fin m) S.carrier →+* MvPolynomial (Fin l) S.carrier :=
          MvPolynomial.eval₂Hom MvPolynomial.C (fun j => M₁ (f j))
        RingHom.congr_fun
          (MvPolynomial.ringHom_ext (f := M₁.comp E₁) (g := E₂.comp M₂)
            (fun c => Eq.trans (congrArg M₁ (MvPolynomial.eval₂Hom_C MvPolynomial.C f c))
              (Eq.trans (MvPolynomial.map_C φ c)
                (Eq.trans (MvPolynomial.eval₂Hom_C MvPolynomial.C (fun j => M₁ (f j)) (φ c)).symm
                  (congrArg E₂ (MvPolynomial.map_C φ c).symm))))
            (fun j => Eq.trans (congrArg M₁ (MvPolynomial.eval₂Hom_X' MvPolynomial.C f j))
              (Eq.trans (MvPolynomial.eval₂Hom_X' MvPolynomial.C (fun j => M₁ (f j)) j).symm
                (congrArg E₂ (MvPolynomial.map_X φ j).symm))))
          (g k))
      (fun _ i => funext fun _ => MvPolynomial.map_X φ i)
  map_id R :=
    let T := polyTheory R.carrier
    let extM : ∀ (F G : T.Morphism T),
        @LawvereTheory.Morphism.map T T F = @LawvereTheory.Morphism.map T T G → F = G :=
      fun F G h =>
        LawvereTheory.Morphism.casesOn
          (motive := fun F' =>
            @LawvereTheory.Morphism.map T T F' = @LawvereTheory.Morphism.map T T G → F' = G) F
          (fun m₁ i₁ c₁ p₁ =>
            LawvereTheory.Morphism.casesOn
              (motive := fun G' =>
                @m₁ = @LawvereTheory.Morphism.map T T G' →
                  LawvereTheory.Morphism.mk m₁ i₁ c₁ p₁ = G') G
              (fun m₂ i₂ c₂ p₂ (hm : @m₁ = @m₂) =>
                Eq.ndrec
                  (motive := fun (m : ∀ {a b : ℕ}, T.HomArity a b → T.HomArity a b) =>
                    ∀ (i : ∀ n, m (T.cat.id ⟨n⟩) = T.cat.id ⟨n⟩)
                      (c : ∀ {l m' n} (f : T.HomArity l m') (g : T.HomArity m' n),
                        m (T.cat.comp f g) = T.cat.comp (m f) (m g))
                      (p : ∀ n k, m (T.proj n k) = T.proj n k),
                      LawvereTheory.Morphism.mk m₁ i₁ c₁ p₁ =
                        LawvereTheory.Morphism.mk m i c p)
                  (fun _ _ _ => rfl) hm i₂ c₂ p₂)) h
    extM _ _ (funext fun _ => funext fun _ => funext fun f => funext fun k =>
      MvPolynomial.map_id (f k))
  map_comp {R S U} φ ψ :=
    let TR := polyTheory R.carrier
    let TU := polyTheory U.carrier
    let extM : ∀ (F G : TR.Morphism TU),
        @LawvereTheory.Morphism.map TR TU F = @LawvereTheory.Morphism.map TR TU G → F = G :=
      fun F G h =>
        LawvereTheory.Morphism.casesOn
          (motive := fun F' =>
            @LawvereTheory.Morphism.map TR TU F' = @LawvereTheory.Morphism.map TR TU G →
              F' = G) F
          (fun m₁ i₁ c₁ p₁ =>
            LawvereTheory.Morphism.casesOn
              (motive := fun G' =>
                @m₁ = @LawvereTheory.Morphism.map TR TU G' →
                  LawvereTheory.Morphism.mk m₁ i₁ c₁ p₁ = G') G
              (fun m₂ i₂ c₂ p₂ (hm : @m₁ = @m₂) =>
                Eq.ndrec
                  (motive := fun (m : ∀ {a b : ℕ}, TR.HomArity a b → TU.HomArity a b) =>
                    ∀ (i : ∀ n, m (TR.cat.id ⟨n⟩) = TU.cat.id ⟨n⟩)
                      (c : ∀ {l m' n} (f : TR.HomArity l m') (g : TR.HomArity m' n),
                        m (TR.cat.comp f g) = TU.cat.comp (m f) (m g))
                      (p : ∀ n k, m (TR.proj n k) = TU.proj n k),
                      LawvereTheory.Morphism.mk m₁ i₁ c₁ p₁ =
                        LawvereTheory.Morphism.mk m i c p)
                  (fun _ _ _ => rfl) hm i₂ c₂ p₂)) h
    extM _ _ (funext fun _ => funext fun _ => funext fun f => funext fun k =>
      (MvPolynomial.map_map φ ψ (f k)).symm)

/-- The functor `R ↦ T^poly_R` from commutative rings to Lawvere theories. -/
noncomputable def ringPolyFunctor : CommRng.{u} ⥤ LawvereTheory.{u} where
  obj R := polyTheory R.carrier
  map {R S} φ := rigPolyFunctor.map (X := CommRig.mk R.carrier) (Y := CommRig.mk S.carrier) φ
  map_id R := rigPolyFunctor.map_id (CommRig.mk R.carrier)
  map_comp {R S T} φ ψ := rigPolyFunctor.map_comp
    (X := CommRig.mk R.carrier) (Y := CommRig.mk S.carrier) (Z := CommRig.mk T.carrier) φ ψ

/-- There exists a functor `P` from commutative Lawvere theories to general Lawvere theories that
sends `T^lin_R` to `T^poly_R` naturally for every commutative rig `R` (and hence for every
commutative ring `R`), whereas no functor sending `T^lin_R` to `T^poly_R` up to isomorphism for
every commutative ring `R` is either a left adjoint or a right adjoint. -/
theorem main :
    (∃ P : CommLawvereTheory.{u} ⥤ LawvereTheory.{u},
      Nonempty (rigLinearFunctor.{u} ⋙ P ≅ rigPolyFunctor.{u}) ∧
      Nonempty (ringLinearFunctor.{u} ⋙ P ≅ ringPolyFunctor.{u})) ∧
    (∀ P : CommLawvereTheory.{u} ⥤ LawvereTheory.{u},
      (∀ (R : Type u) [CommRing R], Nonempty (P.obj (commLinearTheory R) ≅ polyTheory R)) →
      ¬ P.IsLeftAdjoint ∧ ¬ P.IsRightAdjoint) := by
  sorry

end OMA.S_mo_212081
