import Mathlib

/-!
# Zink's exact sequence for Witt vectors of nilpotent ℤ_{(p)}-algebras

Source: https://mathoverflow.net/questions/511783

In Thomas Zink's paper *The display of a formal p-divisible group* (Astérisque 278,
2002; p. 108, Equation 211), for any prime `p` and any nilpotent commutative
`ℤ_{(p)}`-algebra `N`, there is a short exact sequence of abelian groups
```
  0 → Ŵ(N) —(· F - 1)→ Ŵ(N) —hex→ Ĝ_m(N) → 0
```
where `Ŵ(N)` is the group of finitely supported `p`-typical Witt vectors with
entries in `N`, `Ĝ_m(N) = 1 + N` is the multiplicative group of principal units,
right multiplication `· F` in Cartier notation is the Witt vector Verschiebung
operator `V : Ŵ(N) → Ŵ(N)`, and `hex(x₀, x₁, …) = ∏_{k ≥ 0} E_p(x_k)` is given by
the Artin–Hasse exponential `E_p(T) = exp(∑_{m ≥ 0} T^{p^m} / p^m) ∈ ℤ_{(p)}[[T]]`.

Zink states that exactness reduces to the case where `N` is a `ℚ`-algebra without
writing out the reduction. We formalize:
1. Integrality of the Artin–Hasse exponential over `ℤ_{(p)}`;
2. The functorial reduction from arbitrary nilpotent ideals `N ◁ R` of
   `ℤ_{(p)}`-algebras to nilpotent ideals of `ℚ`-algebras (free torsion-free
   presentation `P → R` embedding into a `ℚ`-algebra `Q`, torsion-free descent
   from `Q` to any subideal `J ⊆ I_P`, and quotient descent along
   `0 → K → I_P → N → 0` via the 3×3 / Snake Lemma);
3. Unconditional exactness of Zink's sequence (Eq. 211) for all nilpotent
   `ℤ_{(p)}`-algebras `(R, N)`.
-/

namespace OMA.S_mo_511783

noncomputable section

universe u

/-- The localization `ℤ_{(p)}` of `ℤ` at `p`, realized as the subring of rationals whose
reduced denominator is coprime to `p`. -/
def ZLoc (p : ℕ) : Subring ℚ where
  carrier := {q : ℚ | Nat.Coprime q.den p}
  zero_mem' := Nat.coprime_one_left p
  one_mem' := Nat.coprime_one_left p
  add_mem' := fun {a b} ha hb => (ha.mul_left hb).coprime_dvd_left (Rat.add_den_dvd a b)
  neg_mem' := fun {_} ha => ha
  mul_mem' := fun {a b} ha hb => (ha.mul_left hb).coprime_dvd_left (Rat.mul_den_dvd a b)

/-- Truncated Artin–Hasse logarithm polynomial `∑_{m=0}^N T^{p^m} / p^m ∈ ℚ[T]`. -/
def artinHasseLogPoly (p N : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (N + 1), Polynomial.C ((1 : ℚ) / (p : ℚ) ^ m) * Polynomial.X ^ (p ^ m)

/-- The `n`-th Taylor coefficient of the Artin–Hasse exponential
`E_p(T) = exp(∑_{m ≥ 0} T^{p^m} / p^m) ∈ ℚ[[T]]`. -/
def artinHasseCoeff (p n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * (artinHasseLogPoly p n) ^ k).coeff n

/-- Coercion of a rational number into `ℤ_{(p)}` when its denominator is coprime to `p`
(and `0` otherwise; `main` proves `artinHasseCoeff p n ∈ ZLoc p` for all `n`). -/
def ratToZLoc (p : ℕ) (q : ℚ) : ZLoc p :=
  if h : Nat.Coprime q.den p then ⟨q, h⟩ else 0

/-- Evaluation of the Artin–Hasse exponential `E_p(a)` for `a` in a nilpotent ideal `N`
of a `ℤ_{(p)}`-algebra `R`. -/
def artinHasse (p : ℕ) {R : Type u} [CommRing R] [Algebra (ZLoc p) R]
    (N : Ideal R) (a : R) : R :=
  ∑ n ∈ Finset.range (sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}),
    algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n

/-- Predicate cutting out the subgroup `Ŵ(N) ⊆ W(R)` of finitely supported `p`-typical
Witt vectors whose coordinates lie in `N`. -/
def IsInWHat (p : ℕ) {R : Type u} [CommRing R] (N : Ideal R) (x : WittVector p R) : Prop :=
  (∀ n : ℕ, x.coeff n ∈ N) ∧ ∃ M : ℕ, ∀ n : ℕ, M ≤ n → x.coeff n = 0

/-- Minimal support bound `M` beyond which all coordinates of `x` vanish. -/
def suppBound {p : ℕ} {R : Type u} [CommRing R] (x : WittVector p R) : ℕ :=
  sInf {M : ℕ | ∀ n : ℕ, M ≤ n → x.coeff n = 0}

/-- Zink's Artin–Hasse exponential map `hex : Ŵ(N) → Ĝ_m(N)`, sending `(x₀, x₁, …)` to
`∏_{k ≥ 0} E_p(x_k)`. -/
def hexFun (p : ℕ) {R : Type u} [CommRing R] [Algebra (ZLoc p) R]
    (N : Ideal R) (x : WittVector p R) : R :=
  ∏ k ∈ Finset.range (suppBound x), artinHasse p N (x.coeff k)

/-- The multiplicative group `Ĝ_m(N) = 1 + N ⊆ R`. -/
def GmHat {R : Type u} [CommRing R] (N : Ideal R) : Set R :=
  {u : R | u - 1 ∈ N}

/-- Zink's operator `· F - 1` on `W(R)`, equal in Witt-vector notation to `V - 1`. -/
def vSubId (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] (x : WittVector p R) :
    WittVector p R :=
  WittVector.verschiebung x - x

/-- Exactness of Zink's sequence (Eq. 211)
`0 → Ŵ(N) —(V - 1)→ Ŵ(N) —hex→ Ĝ_m(N) → 1`
for a nilpotent ideal `N` of a `ℤ_{(p)}`-algebra `R`. -/
def ZinkExactSeq (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [Algebra (ZLoc p) R]
    (N : Ideal R) : Prop :=
  (IsInWHat p N 0 ∧
    (∀ x y, IsInWHat p N x → IsInWHat p N y → IsInWHat p N (x + y)) ∧
    (∀ x, IsInWHat p N x → IsInWHat p N (-x)) ∧
    (∀ x, IsInWHat p N x → IsInWHat p N (WittVector.verschiebung x)) ∧
    (∀ x, IsInWHat p N x → hexFun p N x ∈ GmHat N) ∧
    hexFun p N 0 = 1 ∧
    (∀ x y, IsInWHat p N x → IsInWHat p N y →
      hexFun p N (x + y) = hexFun p N x * hexFun p N y)) ∧
  (∀ x, IsInWHat p N x → vSubId p x = 0 → x = 0) ∧
  (∀ x, IsInWHat p N x →
    (hexFun p N x = 1 ↔ ∃ y, IsInWHat p N y ∧ vSubId p y = x)) ∧
  (∀ u ∈ GmHat N, ∃ x, IsInWHat p N x ∧ hexFun p N x = u)

/-- Zink's exact sequence (Eq. 211) and its explicit reduction to nilpotent `ℚ`-algebras:
1. Every Taylor coefficient of the Artin–Hasse exponential `E_p(T)` lies in `ℤ_{(p)}`.
2. Every nilpotent ideal `N ◁ R` of a `ℤ_{(p)}`-algebra is a surjective image of a
   nilpotent ideal `I_P ◁ P` of a `ℤ_{(p)}`-algebra `P` admitting an injective
   `ℤ_{(p)}`-algebra homomorphism `ι : P → Q` into a `ℚ`-algebra `Q` with a nilpotent
   ideal `I_Q ◁ Q` such that `I_P = I_Q.comap ι`.
3. Exactness descends along injective maps into `ℚ`-algebras (to every subideal
   `J ≤ I_Q.comap ι`) and along surjections of nilpotent ideals (via the 3×3 diagram
   chase on `0 → K → I_P → N → 0`).
4. Consequently, `0 → Ŵ(N) —(V - 1)→ Ŵ(N) —hex→ Ĝ_m(N) → 1` is exact for every
   prime `p` and every nilpotent ideal `N` of every `ℤ_{(p)}`-algebra `R`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ n : ℕ, artinHasseCoeff p n ∈ ZLoc p) ∧
      (∀ (R : Type u) [CommRing R] [Algebra (ZLoc p) R] (N : Ideal R), IsNilpotent N →
        ∃ (P Q : Type u) (_ : CommRing P) (_ : Algebra (ZLoc p) P)
          (_ : CommRing Q) (_ : Algebra ℚ Q) (_ : Algebra (ZLoc p) Q)
          (_ : IsScalarTower (ZLoc p) ℚ Q)
          (I_P : Ideal P) (I_Q : Ideal Q)
          (φ : P →ₐ[ZLoc p] R) (ι : P →ₐ[ZLoc p] Q),
          IsNilpotent I_P ∧ IsNilpotent I_Q ∧
          (∀ x ∈ I_P, φ x ∈ N) ∧ (∀ y ∈ N, ∃ x ∈ I_P, φ x = y) ∧
          Function.Injective ι ∧ I_P = I_Q.comap ι.toRingHom) ∧
      (∀ (P Q : Type u) [CommRing P] [Algebra (ZLoc p) P]
          [CommRing Q] [Algebra ℚ Q] [Algebra (ZLoc p) Q] [IsScalarTower (ZLoc p) ℚ Q]
          (J : Ideal P) (I_Q : Ideal Q) (ι : P →ₐ[ZLoc p] Q),
          IsNilpotent I_Q → Function.Injective ι → (∀ x ∈ J, ι x ∈ I_Q) →
          ZinkExactSeq p Q I_Q → ZinkExactSeq p P J) ∧
      (∀ (P R : Type u) [CommRing P] [Algebra (ZLoc p) P]
          [CommRing R] [Algebra (ZLoc p) R]
          (I_P : Ideal P) (N : Ideal R) (φ : P →ₐ[ZLoc p] R),
          IsNilpotent I_P → IsNilpotent N →
          (∀ x ∈ I_P, φ x ∈ N) → (∀ y ∈ N, ∃ x ∈ I_P, φ x = y) →
          ZinkExactSeq p P (I_P ⊓ RingHom.ker φ.toRingHom) →
          ZinkExactSeq p P I_P → ZinkExactSeq p R N) ∧
      (∀ (R : Type u) [CommRing R] [Algebra (ZLoc p) R] (N : Ideal R), IsNilpotent N →
        ZinkExactSeq p R N) := by
  sorry

end

end OMA.S_mo_511783
