import Mathlib

/-!
# Real Representation Ring of U(n) and the Adjoint Representation (MO 426714)

Formalizes both questions of MathOverflow 426714 for every `n ≥ 1`:
1. An explicit generators-and-relations presentation of the real representation ring `RO(U(n))`
   (identified via torus characters with the complex-conjugation fixed subring of
   `R(U(n)) = ℤ[λ₁, ..., λₙ, λₙ⁻¹]`), together with a realization of every generator as the
   character of an explicit finite-dimensional real representation of `U(n)`.
2. An explicit description of the real adjoint representation `Ad(U(n))` on the Lie algebra
   `u(n) = skewAdjoint (Matrix (Fin n) (Fin n) ℂ)`: its torus character, its exact identification
   in the generators of `RO(U(n))`, the real-representation relation
   `r(λ₁)² = r(λ₁²) + 2 * Ad(U(n))`, and its decomposition `u(n) = ℝ · (i Iₙ) ⊕ su(n)` into the
   1-dimensional trivial real representation and the `(n² - 1)`-dimensional real representation
   `su(n)` (which is irreducible over `ℝ` for every `n ≥ 2`).
-/

namespace OMA.S_mo_426714

noncomputable section

/-- Character ring `ℤ[t₁±¹, ..., tₙ±¹]` of the maximal torus `Tⁿ ⊂ U(n)`. -/
abbrev TorusRing (n : ℕ) : Type :=
  AddMonoidAlgebra ℤ (Fin n → ℤ)

/-- Coordinate permutation on the weight lattice `Fin n → ℤ`. -/
def permWeightHom (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun w i := w (σ i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Weyl group `Sₙ` action on the maximal torus character ring `TorusRing n`. -/
def permAct (n : ℕ) (σ : Equiv.Perm (Fin n)) : TorusRing n →+* TorusRing n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (permWeightHom n σ)

/-- The complex representation ring `R(U(n)) ≅ R(Tⁿ)^{Sₙ}` as a subring of `TorusRing n`. -/
def ComplexRepRing (n : ℕ) : Subring (TorusRing n) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n), permAct n σ f = f}
  mul_mem' {a b} ha hb σ :=
    (map_mul (permAct n σ) a b).trans (congrArg₂ (· * ·) (ha σ) (hb σ))
  one_mem' σ := map_one (permAct n σ)
  add_mem' {a b} ha hb σ :=
    (map_add (permAct n σ) a b).trans (congrArg₂ (· + ·) (ha σ) (hb σ))
  zero_mem' σ := map_zero (permAct n σ)
  neg_mem' {a} ha σ := (map_neg (permAct n σ) a).trans (congrArg Neg.neg (ha σ))

/-- Negation on the weight lattice `Fin n → ℤ`, inducing complex conjugation of characters. -/
def negWeightHom (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun w := -w
  map_zero' := neg_zero
  map_add' := neg_add

/-- Complex conjugation involution `τ : tⱼ ↦ tⱼ⁻¹` on `TorusRing n`. -/
def conjInv (n : ℕ) : TorusRing n →+* TorusRing n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (negWeightHom n)

/-- The real representation ring `RO(U(n)) ≅ R(U(n))^τ` as a subring of `TorusRing n`. -/
def RealRepRing (n : ℕ) : Subring (TorusRing n) where
  carrier := {f | f ∈ ComplexRepRing n ∧ conjInv n f = f}
  mul_mem' {a b} ha hb :=
    ⟨(ComplexRepRing n).mul_mem ha.1 hb.1,
      (map_mul (conjInv n) a b).trans (congrArg₂ (· * ·) ha.2 hb.2)⟩
  one_mem' := ⟨(ComplexRepRing n).one_mem, map_one (conjInv n)⟩
  add_mem' {a b} ha hb :=
    ⟨(ComplexRepRing n).add_mem ha.1 hb.1,
      (map_add (conjInv n) a b).trans (congrArg₂ (· + ·) ha.2 hb.2)⟩
  zero_mem' := ⟨(ComplexRepRing n).zero_mem, map_zero (conjInv n)⟩
  neg_mem' {a} ha :=
    ⟨(ComplexRepRing n).neg_mem ha.1,
      (map_neg (conjInv n) a).trans (congrArg Neg.neg ha.2)⟩

/-- Character `λᵢ = eᵢ(t₁, ..., tₙ)` of the `i`-th exterior power `Λⁱ(ℂⁿ)`. -/
def lambdaChar (n i : ℕ) : TorusRing n :=
  ∑ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
    AddMonoidAlgebra.single (fun j => if j ∈ S then (1 : ℤ) else 0) 1

/-- Character `λₙ⁻¹ = (t₁ ⋯ tₙ)⁻¹` of the inverse determinant representation. -/
def lambdaDetInv (n : ℕ) : TorusRing n :=
  AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) 1

/-- Evaluation of a weight `w : Fin n → ℤ` on a diagonal unitary tuple `z : Fin n → Circle`. -/
def evalWeightHom (n : ℕ) (z : Fin n → Circle) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun w := ∏ j : Fin n, ((z j ^ (Multiplicative.toAdd w j) : Circle) : ℂ)
  map_one' :=
    (Finset.prod_congr rfl fun j _ =>
      congrArg (fun c : Circle => (c : ℂ)) (zpow_zero (z j))).trans Finset.prod_const_one
  map_mul' a b :=
    (Finset.prod_congr rfl fun j _ =>
      (congrArg (fun c : Circle => (c : ℂ))
        (zpow_add (z j) (Multiplicative.toAdd a j) (Multiplicative.toAdd b j))).trans
        (Circle.coe_mul _ _)).trans
      (Finset.prod_mul_distrib)

/-- Evaluation of a torus character `f ∈ TorusRing n` at `diag(z₁, ..., zₙ)`. -/
noncomputable def evalTorus (n : ℕ) (z : Fin n → Circle) : TorusRing n →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (Fin n → ℤ) (evalWeightHom n z)).toRingHom

/-- The `i`-th conjugate-pair coordinate `uᵢ`: `λ_{i+1}` for `i < k - 1`, and `λₙ` for `i = k - 1`,
where `k = (n + 1) / 2`. -/
def pairU (n : ℕ) (i : Fin ((n + 1) / 2)) : TorusRing n :=
  if i.1 + 1 < (n + 1) / 2 then lambdaChar n (i.1 + 1) else lambdaChar n n

/-- The `i`-th conjugate-pair coordinate `vᵢ = τ(uᵢ)`: `λₙ⁻¹ λ_{n-i-1}` for `i < k - 1`, and
`λₙ⁻¹` for `i = k - 1`. -/
def pairV (n : ℕ) (i : Fin ((n + 1) / 2)) : TorusRing n :=
  if i.1 + 1 < (n + 1) / 2 then lambdaDetInv n * lambdaChar n (n - (i.1 + 1)) else lambdaDetInv n

/-- Explicit finite generator set for the real representation ring `RO(U(n))`:
- `s i`: realification `uᵢ + vᵢ` (`r(Λ^{i+1})` for `i < k - 1`, `r(det)` for `i = k - 1`),
- `p i`: `uᵢ vᵢ = λₙ⁻¹ λ_{i+1} λ_{n-i-1}` (`i < k - 1`; note `p 0 = Ad(U(n))` for `n ≥ 3`),
- `w I`: realification `u_I + v_I` for `I ⊆ Fin k` with `|I| ≥ 2`,
- `pz` (even `n = 2m`): `λₙ⁻¹ λₘ²` (note `pz = Ad(U(2))` for `n = 2`),
- `q J` (even `n = 2m`): realification `λₘ (u_J + λₙ⁻¹ v_J)` for `J ⊆ Fin (k - 1)`. -/
inductive ROGen (n : ℕ) : Type
  | s : Fin ((n + 1) / 2) → ROGen n
  | p : Fin ((n + 1) / 2 - 1) → ROGen n
  | w : {I : Finset (Fin ((n + 1) / 2)) // 2 ≤ I.card} → ROGen n
  | pz : n % 2 = 0 → ROGen n
  | q : n % 2 = 0 → Finset (Fin ((n + 1) / 2 - 1)) → ROGen n

/-- Canonical embedding `Fin (k - 1) → Fin k` where `k = (n + 1) / 2`. -/
def embedFin (n : ℕ) (j : Fin ((n + 1) / 2 - 1)) : Fin ((n + 1) / 2) :=
  ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩

/-- Image of a subset `J ⊆ Fin (k - 1)` inside `Fin k`. -/
def embedSub (n : ℕ) (J : Finset (Fin ((n + 1) / 2 - 1))) : Finset (Fin ((n + 1) / 2)) :=
  J.image (embedFin n)

/-- Projection of a subset `S ⊆ Fin k` onto `Fin (k - 1)`. -/
def projSub (n : ℕ) (S : Finset (Fin ((n + 1) / 2))) : Finset (Fin ((n + 1) / 2 - 1)) :=
  Finset.univ.filter fun j => embedFin n j ∈ S

/-- Last index `k - 1 ∈ Fin k` (corresponding to the determinant pair), given `0 < k`. -/
def lastFin (n : ℕ) (h : 0 < (n + 1) / 2) : Fin ((n + 1) / 2) :=
  ⟨(n + 1) / 2 - 1, Nat.sub_lt h Nat.zero_lt_one⟩

/-- Character in `TorusRing n` assigned to each generator `g : ROGen n`. -/
def roGenChar (n : ℕ) : ROGen n → TorusRing n
  | .s i => pairU n i + pairV n i
  | .p j => pairU n (embedFin n j) * pairV n (embedFin n j)
  | .w I => (∏ i ∈ I.1, pairU n i) + (∏ i ∈ I.1, pairV n i)
  | .pz _ => lambdaDetInv n * lambdaChar n (n / 2) * lambdaChar n (n / 2)
  | .q _ J =>
      lambdaChar n (n / 2) *
        ((∏ j ∈ J, pairU n (embedFin n j)) +
          lambdaDetInv n * (∏ j ∈ J, pairV n (embedFin n j)))

/-- Ring homomorphism `ℤ[ROGen n] →+* TorusRing n` evaluating generators at `roGenChar n`. -/
noncomputable def roEvalMap (n : ℕ) : MvPolynomial (ROGen n) ℤ →+* TorusRing n :=
  MvPolynomial.eval₂Hom (Int.castRingHom (TorusRing n)) (roGenChar n)

/-- Product `s_S = ∏_{i ∈ S} X (s i)` in `ℤ[ROGen n]`. -/
noncomputable def sProd (n : ℕ) (S : Finset (Fin ((n + 1) / 2))) : MvPolynomial (ROGen n) ℤ :=
  ∏ i ∈ S, MvPolynomial.X (.s i)

/-- Generator `p_i` for `i < k - 1`, and `1` for the determinant index `i = k - 1`. -/
noncomputable def pTerm (n : ℕ) (i : Fin ((n + 1) / 2)) : MvPolynomial (ROGen n) ℤ :=
  if h : i.1 < (n + 1) / 2 - 1 then MvPolynomial.X (.p ⟨i.1, h⟩) else 1

/-- Product `p_S = ∏_{i ∈ S} pTerm n i` in `ℤ[ROGen n]`. -/
noncomputable def pProd (n : ℕ) (S : Finset (Fin ((n + 1) / 2))) : MvPolynomial (ROGen n) ℤ :=
  ∏ i ∈ S, pTerm n i

/-- Uniform notation `W_I` in `ℤ[ROGen n]`: `X (w I)` for `|I| ≥ 2`, `s_I` for `|I| = 1`, and `2`
for `I = ∅`. -/
noncomputable def wPoly (n : ℕ) (I : Finset (Fin ((n + 1) / 2))) : MvPolynomial (ROGen n) ℤ :=
  if h : 2 ≤ I.card then MvPolynomial.X (.w ⟨I, h⟩)
  else if I.card = 1 then sProd n I
  else 2

/-- Product `s_J` for `J ⊆ Fin (k - 1)`. -/
noncomputable def sProdSub (n : ℕ) (J : Finset (Fin ((n + 1) / 2 - 1))) :
    MvPolynomial (ROGen n) ℤ :=
  sProd n (embedSub n J)

/-- Product `p_J` for `J ⊆ Fin (k - 1)`. -/
noncomputable def pProdSub (n : ℕ) (J : Finset (Fin ((n + 1) / 2 - 1))) :
    MvPolynomial (ROGen n) ℤ :=
  pProd n (embedSub n J)

/-- Linear syzygy relation `R_I` for `|I| ≥ 3`:
`∑_{J ⊆ I} (-1)^{|J|} s_{I \ J} W_J - W_I = 0`. -/
noncomputable def roLinearRel (n : ℕ) (I : Finset (Fin ((n + 1) / 2))) :
    MvPolynomial (ROGen n) ℤ :=
  (∑ J ∈ I.powerset, (-1 : MvPolynomial (ROGen n) ℤ) ^ J.card * sProd n (I \ J) * wPoly n J) -
    wPoly n I

/-- Quadratic multiplication relation for `W_I * W_J` (`|I|, |J| ≥ 2`). -/
noncomputable def roWWRel (n : ℕ)
    (I J : {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card}) : MvPolynomial (ROGen n) ℤ :=
  MvPolynomial.X (.w I) * MvPolynomial.X (.w J) -
    ((∑ E ∈ (I.1 ∩ J.1).powerset,
        (-1 : MvPolynomial (ROGen n) ℤ) ^ ((I.1 ∩ J.1).card - E.card) *
          pProd n ((I.1 ∩ J.1) \ E) * sProd n E * wPoly n (symmDiff I.1 J.1 ∪ E)) +
      pProd n (I.1 ∩ J.1) *
        ∑ D ∈ (J.1 \ I.1).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
            sProd n ((J.1 \ I.1) \ D) * wPoly n ((I.1 \ J.1) ∪ D))

/-- Quadratic multiplication relation for `q_J * q_K` in the even case `n = 2m`. -/
noncomputable def roQQRel (n : ℕ) (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
    (J K : Finset (Fin ((n + 1) / 2 - 1))) : MvPolynomial (ROGen n) ℤ :=
  MvPolynomial.X (.q he J) * MvPolynomial.X (.q he K) -
    MvPolynomial.X (.pz he) *
      ((∑ E ∈ (J ∩ K).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((J ∩ K).card - E.card) *
            pProdSub n ((J ∩ K) \ E) * sProdSub n E *
            wPoly n (insert (lastFin n hpos) (embedSub n (symmDiff J K ∪ E)))) +
        pProdSub n (J ∩ K) *
          ∑ D ∈ (J \ K).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((J \ K) \ D) * wPoly n (embedSub n ((K \ J) ∪ D)))

/-- Mixed multiplication relation for `W_I * q_J` in the even case `n = 2m`. -/
noncomputable def roWQRel (n : ℕ) (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
    (I : {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card})
    (J : Finset (Fin ((n + 1) / 2 - 1))) : MvPolynomial (ROGen n) ℤ :=
  let Ip := projSub n I.1
  MvPolynomial.X (.w I) * MvPolynomial.X (.q he J) -
    if lastFin n hpos ∉ I.1 then
      (∑ E ∈ (Ip ∩ J).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
            pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
            MvPolynomial.X (.q he (symmDiff Ip J ∪ E))) +
        pProdSub n (Ip ∩ J) *
          ∑ D ∈ (Ip \ J).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((Ip \ J) \ D) * MvPolynomial.X (.q he ((J \ Ip) ∪ D))
    else
      (∑ E ∈ (Ip ∩ J).powerset,
          (-1 : MvPolynomial (ROGen n) ℤ) ^ ((Ip ∩ J).card - E.card) *
            pProdSub n ((Ip ∩ J) \ E) * sProdSub n E *
            (MvPolynomial.X (.s (lastFin n hpos)) *
                MvPolynomial.X (.q he (symmDiff Ip J ∪ E)) -
              ∑ D ∈ (symmDiff Ip J ∪ E).powerset,
                (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
                  sProdSub n ((symmDiff Ip J ∪ E) \ D) * MvPolynomial.X (.q he D))) +
        pProdSub n (Ip ∩ J) *
          ∑ D ∈ (J \ Ip).powerset,
            (-1 : MvPolynomial (ROGen n) ℤ) ^ D.card *
              sProdSub n ((J \ Ip) \ D) * MvPolynomial.X (.q he ((Ip \ J) ∪ D))

/-- Complete finite set of defining relations for `RO(U(n))` in `ℤ[ROGen n]`. -/
def RORelations (n : ℕ) : Set (MvPolynomial (ROGen n) ℤ) :=
  {r | (∃ I : Finset (Fin ((n + 1) / 2)), 3 ≤ I.card ∧ r = roLinearRel n I) ∨
       (∃ I J : {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card}, r = roWWRel n I J) ∨
       (∃ (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
          (J K : Finset (Fin ((n + 1) / 2 - 1))), r = roQQRel n he hpos J K) ∨
       (∃ (he : n % 2 = 0) (hpos : 0 < (n + 1) / 2)
          (I : {S : Finset (Fin ((n + 1) / 2)) // 2 ≤ S.card})
          (J : Finset (Fin ((n + 1) / 2 - 1))), r = roWQRel n he hpos I J)}

/-- Conjugation by a unitary matrix `u ∈ U(n)` as an `ℝ`-linear endomorphism of the Lie algebra
`u(n) = skewAdjoint (Matrix (Fin n) (Fin n) ℂ)`. -/
def adjointEnd (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    skewAdjoint (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℝ] skewAdjoint (Matrix (Fin n) (Fin n) ℂ) where
  toFun A := ⟨u.1 * A.1 * star u.1, skewAdjoint.conjugate A.2 u.1⟩
  map_add' A B := Subtype.ext ((congrArg (· * star u.1) (mul_add u.1 A.1 B.1)).trans
    (add_mul _ _ _))
  map_smul' r A := Subtype.ext
    ((congrArg (· * star u.1) (Algebra.mul_smul_comm r u.1 A.1)).trans
      (Algebra.smul_mul_assoc r (u.1 * A.1) (star u.1)))

/-- The real adjoint representation `Ad(U(n))` on the Lie algebra
`u(n) = skewAdjoint (Matrix (Fin n) (Fin n) ℂ)`. -/
def adjointRep (n : ℕ) :
    Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ)
      (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) where
  toFun := adjointEnd n
  map_one' := LinearMap.ext fun A => Subtype.ext
    ((congrArg (fun M => 1 * A.1 * M) (star_one (Matrix (Fin n) (Fin n) ℂ))).trans
      ((congrArg (· * 1) (one_mul A.1)).trans (mul_one A.1)))
  map_mul' u v := LinearMap.ext fun A => Subtype.ext
    ((congrArg (fun M => (u.1 * v.1) * A.1 * M) (star_mul u.1 v.1)).trans
      ((congrArg (· * (star v.1 * star u.1)) (mul_assoc u.1 v.1 A.1)).trans
        ((mul_assoc u.1 (v.1 * A.1) (star v.1 * star u.1)).trans
          ((congrArg (u.1 * ·) (mul_assoc (v.1 * A.1) (star v.1) (star u.1)).symm).trans
            (mul_assoc u.1 (v.1 * A.1 * star v.1) (star u.1)).symm))))

/-- Central element `i • Iₙ ∈ u(n)`. -/
def centralElement (n : ℕ) : skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ),
    skewAdjoint.mem_iff.mpr
      ((star_smul Complex.I (1 : Matrix (Fin n) (Fin n) ℂ)).trans
        ((congrArg₂ (· • ·) Complex.conj_I (star_one _)).trans (neg_smul Complex.I 1)))⟩

/-- The 1-dimensional central subrepresentation `ℝ · (i Iₙ) ⊂ u(n)`. -/
def centerSubrep (n : ℕ) : Submodule ℝ (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) :=
  Submodule.span ℝ {centralElement n}

/-- The traceless subrepresentation `su(n) = {A ∈ u(n) | tr(A) = 0} ⊂ u(n)`. -/
def suSubrep (n : ℕ) : Submodule ℝ (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)) where
  carrier := {A | Matrix.trace A.1 = 0}
  add_mem' {A B} hA hB :=
    (Matrix.trace_add A.1 B.1).trans ((congrArg₂ (· + ·) hA hB).trans (add_zero 0))
  zero_mem' := Matrix.trace_zero (Fin n) ℂ
  smul_mem' r {A} hA :=
    (Matrix.trace_smul (r : ℂ) A.1).trans
      ((congrArg ((r : ℂ) • ·) hA).trans (smul_zero (r : ℂ)))

/-- Torus character `λ₁ · τ(λ₁)` of the adjoint representation `Ad(U(n))`. -/
def adChar (n : ℕ) : TorusRing n :=
  lambdaChar n 1 * conjInv n (lambdaChar n 1)

/-- Main theorem resolving both questions of MO 426714 for every `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, (hn : 1 ≤ n) →
      -- (1) Complex representation ring R(U(n)) = ℤ[λ₁, ..., λₙ, λₙ⁻¹] and conjugation action
      (lambdaChar n n * lambdaDetInv n = 1) ∧
      (∀ i ≤ n, conjInv n (lambdaChar n i) = lambdaDetInv n * lambdaChar n (n - i)) ∧
      (∃ e : Localization.Away
          (MvPolynomial.X (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) :
            MvPolynomial (Fin n) ℤ) ≃+* ComplexRepRing n,
        ∀ i : Fin n,
          (e (algebraMap (MvPolynomial (Fin n) ℤ) _ (MvPolynomial.X i)) : TorusRing n) =
            lambdaChar n (i.1 + 1)) ∧
      -- (2) Explicit generators-and-relations presentation of RO(U(n))
      (Set.range (roEvalMap n) = (RealRepRing n : Set (TorusRing n))) ∧
      (RingHom.ker (roEvalMap n) = Ideal.span (RORelations n)) ∧
      (∃ e : (MvPolynomial (ROGen n) ℤ ⧸ Ideal.span (RORelations n)) ≃+* RealRepRing n,
        ∀ P : MvPolynomial (ROGen n) ℤ,
          (e (Ideal.Quotient.mk _ P) : TorusRing n) = roEvalMap n P) ∧
      -- (3) Every generator of RO(U(n)) is realized by an explicit finite-dim real rep of U(n)
      (∀ g : ROGen n,
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : FiniteDimensional ℝ V)
          (ρ : Representation ℝ (Matrix.unitaryGroup (Fin n) ℂ) V),
          ∀ (z : Fin n → Circle) (u : Matrix.unitaryGroup (Fin n) ℂ),
            u.1 = Matrix.diagonal (fun j => (z j : ℂ)) →
            ((LinearMap.trace ℝ V (ρ u) : ℝ) : ℂ) = evalTorus n z (roGenChar n g)) ∧
      -- (4) Adjoint representation character, identification in RO(U(n)), and real relation
      (∀ (z : Fin n → Circle) (u : Matrix.unitaryGroup (Fin n) ℂ),
        u.1 = Matrix.diagonal (fun j => (z j : ℂ)) →
        ((LinearMap.trace ℝ _ (adjointRep n u) : ℝ) : ℂ) = evalTorus n z (adChar n)) ∧
      (n = 1 → adChar n = 1) ∧
      (∀ h : n % 2 = 0, n = 2 → adChar n = roGenChar n (.pz h)) ∧
      (∀ h : 0 < (n + 1) / 2 - 1, adChar n = roGenChar n (.p ⟨0, h⟩)) ∧
      ((lambdaChar n 1 + conjInv n (lambdaChar n 1)) ^ 2 =
        (lambdaChar n 1 ^ 2 + conjInv n (lambdaChar n 1 ^ 2)) + 2 * adChar n) ∧
      -- (5) Real representation decomposition u(n) = ℝ · (i Iₙ) ⊕ su(n) and irreducibility
      (∀ (u : Matrix.unitaryGroup (Fin n) ℂ) (A : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)),
        A ∈ centerSubrep n → adjointRep n u A = A) ∧
      (∀ (u : Matrix.unitaryGroup (Fin n) ℂ) (A : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)),
        A ∈ suSubrep n → adjointRep n u A ∈ suSubrep n) ∧
      (Module.finrank ℝ (centerSubrep n) = 1) ∧
      (Module.finrank ℝ (suSubrep n) = n ^ 2 - 1) ∧
      (IsCompl (centerSubrep n) (suSubrep n)) ∧
      (2 ≤ n →
        ∀ W : Submodule ℝ (skewAdjoint (Matrix (Fin n) (Fin n) ℂ)),
          W ≤ suSubrep n →
          (∀ (u : Matrix.unitaryGroup (Fin n) ℂ) (A : skewAdjoint (Matrix (Fin n) (Fin n) ℂ)),
            A ∈ W → adjointRep n u A ∈ W) →
          W = ⊥ ∨ W = suSubrep n) := by sorry

end

end OMA.S_mo_426714
