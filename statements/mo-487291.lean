import Mathlib

/-!
# MO 487291: Rational points and subgroups of an abelian variety in positive characteristic

Source: https://mathoverflow.net/questions/487291

Let `A` be an abelian variety over `k = AlgebraicClosure (ZMod p)` of dimension `n ≥ 2` and `D`
an ample divisor on `A`. Let `T(A)^{(p')} ≅ (ZHatPrimeTo p)^{2n}` be the prime-to-`p` Tate
module of `A` and `G ≅ (ZHatPrimeTo p)^2` a rank-2 subgroup of `T(A)^{(p')}`. Let
`R_G := G ⊗ (ℚ / ℤ)^{(p')} ⊆ T(A)^{(p')} ⊗ (ℚ / ℤ)^{(p')} = A(k)^{(p')}` be the corresponding
subset of prime-to-`p` rational points of `A`.

Question: Is `R_G ∩ D(k)` non-empty? For simplicity, what if `A` is supersingular?

We formalize the supersingular abelian-surface specialization `A = E × E` (`n = 2`) for a
supersingular elliptic curve `E / AlgebraicClosure (ZMod p)`, with the product-polarization
ample divisor `D = ({P₀} × E) + (E × {Q₀})` (a translate of the principal polarization
`({0} × E) + (E × {0})` on `E × E`) and a rank-2 direct summand `G ⊆ T(E × E)^{(p')}`.
Disproving this specialization refutes both the general and the supersingular questions.
-/

namespace OMA.S_mo_487291

open scoped Classical

/-- Positive integers coprime to `p`, indexing the prime-to-`p` inverse system. -/
abbrev IPrimeTo (p : ℕ) : Type :=
  {m : ℕ // 0 < m ∧ m.Coprime p}

/-- The prime-to-`p` profinite integers `ZHatPrimeTo p = lim_{p ∤ m} ZMod m` as a subring of the
product `∏_{m ∈ IPrimeTo p} ZMod m`. -/
def zHatPrimeToSubring (p : ℕ) : Subring ((m : IPrimeTo p) → ZMod m.1) where
  carrier :=
    {a | ∀ (m n : IPrimeTo p) (h : m.1 ∣ n.1), ZMod.castHom h (ZMod m.1) (a n) = a m}
  mul_mem' {a b} ha hb m n h :=
    (map_mul (ZMod.castHom h (ZMod m.1)) (a n) (b n)).trans
      (congrArg₂ (· * ·) (ha m n h) (hb m n h))
  one_mem' m _n h := map_one (ZMod.castHom h (ZMod m.1))
  add_mem' {a b} ha hb m n h :=
    (map_add (ZMod.castHom h (ZMod m.1)) (a n) (b n)).trans
      (congrArg₂ (· + ·) (ha m n h) (hb m n h))
  zero_mem' m _n h := map_zero (ZMod.castHom h (ZMod m.1))
  neg_mem' {a} ha m n h :=
    (map_neg (ZMod.castHom h (ZMod m.1)) (a n)).trans (congrArg (-·) (ha m n h))

/-- The commutative ring of prime-to-`p` profinite integers `ℤ̂^{(p')}`. -/
abbrev ZHatPrimeTo (p : ℕ) : Type :=
  zHatPrimeToSubring p

/-- The prime-to-`p` Tate module `T(M)^{(p')} = lim_{p ∤ m} M[m]` of an abelian group `M`,
realized as an additive subgroup of `∏_{m ∈ IPrimeTo p} M`. -/
def tateModAddSubgroup (p : ℕ) (M : Type*) [AddCommGroup M] :
    AddSubgroup ((m : IPrimeTo p) → M) where
  carrier :=
    {t | (∀ m : IPrimeTo p, m.1 • t m = 0) ∧
         (∀ (m n : IPrimeTo p), m.1 ∣ n.1 → (n.1 / m.1) • t n = t m)}
  zero_mem' := ⟨fun m => smul_zero m.1, fun m n _ => smul_zero (n.1 / m.1)⟩
  add_mem' {s t} hs ht :=
    ⟨fun m => (smul_add m.1 (s m) (t m)).trans
        ((congrArg₂ (· + ·) (hs.1 m) (ht.1 m)).trans (zero_add 0)),
     fun m n h => (smul_add (n.1 / m.1) (s n) (t n)).trans
        (congrArg₂ (· + ·) (hs.2 m n h) (ht.2 m n h))⟩
  neg_mem' {t} ht :=
    ⟨fun m => (smul_neg m.1 (t m)).trans ((congrArg (-·) (ht.1 m)).trans neg_zero),
     fun m n h => (smul_neg (n.1 / m.1) (t n)).trans (congrArg (-·) (ht.2 m n h))⟩

/-- The prime-to-`p` Tate module `T(M)^{(p')}` of an abelian group `M`. -/
abbrev TateMod (p : ℕ) (M : Type*) [AddCommGroup M] : Type _ :=
  tateModAddSubgroup p M

/-- Coordinatewise `ZHatPrimeTo p`-action on `TateMod p M`. -/
def tateModSMul (p : ℕ) {M : Type*} [AddCommGroup M] (a : ZHatPrimeTo p) (t : TateMod p M) :
    TateMod p M :=
  ⟨fun m => (a.1 m).val • t.1 m,
   ⟨fun m =>
      (smul_comm m.1 (a.1 m).val (t.1 m)).trans
        ((congrArg ((a.1 m).val • ·) (t.2.1 m)).trans (smul_zero (a.1 m).val)),
    fun m n h =>
      letI : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
      letI : NeZero n.1 := ⟨Nat.ne_of_gt n.2.1⟩
      let hcast : ((a.1 n).val : ZMod m.1) = a.1 m :=
        (map_natCast (ZMod.castHom h (ZMod m.1)) (a.1 n).val).symm.trans
          ((congrArg (ZMod.castHom h (ZMod m.1)) (ZMod.natCast_zmod_val (a.1 n))).trans
            (a.2 m n h))
      let hval : (a.1 n).val % m.1 = (a.1 m).val :=
        (ZMod.val_natCast m.1 (a.1 n).val).symm.trans (congrArg ZMod.val hcast)
      let hmod : ((a.1 n).val % m.1) • t.1 m = (a.1 n).val • t.1 m :=
        (zero_add (((a.1 n).val % m.1) • t.1 m)).symm.trans
          ((congrArg (· + ((a.1 n).val % m.1) • t.1 m)
              (((congrArg (((a.1 n).val / m.1) • ·) (t.2.1 m)).trans
                (smul_zero ((a.1 n).val / m.1))).symm.trans
                (mul_nsmul (t.1 m) m.1 ((a.1 n).val / m.1)).symm)).trans
            ((add_nsmul (t.1 m) (m.1 * ((a.1 n).val / m.1)) ((a.1 n).val % m.1)).symm.trans
              (congrArg (· • t.1 m) (Nat.div_add_mod (a.1 n).val m.1))))
      (smul_comm (n.1 / m.1) (a.1 n).val (t.1 n)).trans
        ((congrArg ((a.1 n).val • ·) (t.2.2 m n h)).trans
          (hmod.symm.trans (congrArg (· • t.1 m) hval)))⟩⟩

instance instModuleTateMod (p : ℕ) (M : Type*) [AddCommGroup M] :
    Module (ZHatPrimeTo p) (TateMod p M) where
  smul := tateModSMul p
  one_smul t := Subtype.ext (funext fun m =>
    letI : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
    let hval : (1 : ZMod m.1).val = 1 % m.1 :=
      (congrArg ZMod.val (Nat.cast_one (R := ZMod m.1)).symm).trans (ZMod.val_natCast m.1 1)
    let hmod : (1 % m.1) • t.1 m = (1 : ℕ) • t.1 m :=
      (zero_add ((1 % m.1) • t.1 m)).symm.trans
        ((congrArg (· + (1 % m.1) • t.1 m)
            (((congrArg ((1 / m.1) • ·) (t.2.1 m)).trans (smul_zero (1 / m.1))).symm.trans
              (mul_nsmul (t.1 m) m.1 (1 / m.1)).symm)).trans
          ((add_nsmul (t.1 m) (m.1 * (1 / m.1)) (1 % m.1)).symm.trans
            (congrArg (· • t.1 m) (Nat.div_add_mod 1 m.1))))
    (congrArg (· • t.1 m) hval).trans (hmod.trans (one_nsmul (t.1 m))))
  mul_smul a b t := Subtype.ext (funext fun m =>
    letI : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
    let u := (a.1 m).val * (b.1 m).val
    let hmod : (u % m.1) • t.1 m = u • t.1 m :=
      (zero_add ((u % m.1) • t.1 m)).symm.trans
        ((congrArg (· + (u % m.1) • t.1 m)
            (((congrArg ((u / m.1) • ·) (t.2.1 m)).trans (smul_zero (u / m.1))).symm.trans
              (mul_nsmul (t.1 m) m.1 (u / m.1)).symm)).trans
          ((add_nsmul (t.1 m) (m.1 * (u / m.1)) (u % m.1)).symm.trans
            (congrArg (· • t.1 m) (Nat.div_add_mod u m.1))))
    (congrArg (· • t.1 m) (ZMod.val_mul (a.1 m) (b.1 m))).trans
      (hmod.trans (mul_nsmul' (t.1 m) (a.1 m).val (b.1 m).val)))
  smul_zero a := Subtype.ext (funext fun m => smul_zero (a.1 m).val)
  smul_add a s t := Subtype.ext (funext fun m => smul_add (a.1 m).val (s.1 m) (t.1 m))
  add_smul a b t := Subtype.ext (funext fun m =>
    letI : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
    let u := (a.1 m).val + (b.1 m).val
    let hmod : (u % m.1) • t.1 m = u • t.1 m :=
      (zero_add ((u % m.1) • t.1 m)).symm.trans
        ((congrArg (· + (u % m.1) • t.1 m)
            (((congrArg ((u / m.1) • ·) (t.2.1 m)).trans (smul_zero (u / m.1))).symm.trans
              (mul_nsmul (t.1 m) m.1 (u / m.1)).symm)).trans
          ((add_nsmul (t.1 m) (m.1 * (u / m.1)) (u % m.1)).symm.trans
            (congrArg (· • t.1 m) (Nat.div_add_mod u m.1))))
    (congrArg (· • t.1 m) (ZMod.val_add (a.1 m) (b.1 m))).trans
      (hmod.trans (add_nsmul (t.1 m) (a.1 m).val (b.1 m).val)))
  zero_smul t := Subtype.ext (funext fun m =>
    letI : NeZero m.1 := ⟨Nat.ne_of_gt m.2.1⟩
    (congrArg (· • t.1 m) (ZMod.val_zero (n := m.1))).trans (zero_nsmul (t.1 m)))

/-- The subset `R_G ⊆ M` of prime-to-`p` rational points corresponding to a submodule
`G ⊆ T(M)^{(p')}` under the canonical evaluation map
`T(M)^{(p')} ⊗_{ℤ̂^{(p')}} (ℚ / ℤ)^{(p')} → M`, `t ⊗ (r / m mod ℤ) ↦ r • t_m`.
Because `G` is an additive subgroup and every finite sum `∑ rᵢ • tᵢ(mᵢ)` equals
`(∑ (rᵢ * (M / mᵢ)) • tᵢ)(M)` for `M = ∏ mᵢ ∈ IPrimeTo p`, the image of
`G ⊗_{ℤ̂^{(p')}} (ℚ / ℤ)^{(p')}` in `M` is identically `{t_m | t ∈ G, m ∈ IPrimeTo p}`. -/
def tatePoints {p : ℕ} {M : Type*} [AddCommGroup M]
    (G : Submodule (ZHatPrimeTo p) (TateMod p M)) : Set M :=
  {x | ∃ (t : TateMod p M) (m : IPrimeTo p), t ∈ G ∧ t.1 m = x}

/-- An elliptic curve `E` over `AlgebraicClosure (ZMod p)` is supersingular when it has no
non-trivial `p`-torsion rational points. -/
def IsSupersingular {p : ℕ} [Fact p.Prime]
    (E : WeierstrassCurve (AlgebraicClosure (ZMod p))) : Prop :=
  ∀ P : E.toAffine.Point, p • P = 0 → P = 0

/-- The set of `k`-points of the product-polarization ample divisor
`D = ({P₀} × E) + (E × {Q₀}) = p₁*([P₀]) + p₂*([Q₀])` on the abelian surface `E × E`. -/
def ProductAmpleDivisor {k : Type*} [Field k] (E : WeierstrassCurve k)
    (P₀ Q₀ : E.toAffine.Point) : Set (E.toAffine.Point × E.toAffine.Point) :=
  {xy | xy.1 = P₀ ∨ xy.2 = Q₀}

/-- Specialization of MO 487291 to supersingular product abelian surfaces `A = E × E`,
product-polarization ample divisors `D = ({P₀} × E) + (E × {Q₀})`, and rank-2 direct summands
`G ⊆ T(E × E)^{(p')}`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (E : WeierstrassCurve (AlgebraicClosure (ZMod p)))
      [E.IsElliptic],
      IsSupersingular E →
      Nonempty (TateMod p (E.toAffine.Point × E.toAffine.Point) ≃ₗ[ZHatPrimeTo p]
        (Fin 4 → ZHatPrimeTo p)) →
      ∀ (P₀ Q₀ : E.toAffine.Point)
        (G : Submodule (ZHatPrimeTo p) (TateMod p (E.toAffine.Point × E.toAffine.Point))),
        Nonempty (G ≃ₗ[ZHatPrimeTo p] (Fin 2 → ZHatPrimeTo p)) →
        (∃ H : Submodule (ZHatPrimeTo p) (TateMod p (E.toAffine.Point × E.toAffine.Point)),
          IsCompl G H) →
        (tatePoints G ∩ ProductAmpleDivisor E P₀ Q₀).Nonempty := by
  sorry

end OMA.S_mo_487291
