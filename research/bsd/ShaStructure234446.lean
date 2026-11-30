-- SPDX-License-Identifier: Apache-2.0
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Tactic

/-!
# Elementary divisors of Tate–Shafarevich for 234446.a1 in the 3-tower

Let E be y² + xy = x³ − x² − 79x + 289, let Kₙ be the degree 3ⁿ
layer of the cyclotomic ℤ₃-extension of ℚ, and put Aₙ = Sha(E/Kₙ)[3^∞].
The earlier certificates prove that Aₙ is finite, restriction is injective
from K₂ onward, and the groups through K₃ are trivial. For n ≥ 3 write
qₙ for the dimension of Aₙ/res Aₙ₋₁ over 𝔽₃. Those quotients are killed
by 3 and satisfy

  4 qₙ = 3ⁿ − 27 for odd n,
  4 qₙ = 3ⁿ − 9 for even n.

In particular q₃ = 0. These are the inputs from the finite-layer order and
relative growth calculations.
[ShaGrowth234446.lean and AbsoluteSha234446.lean](https://github.com/manolosake/open-math-agents/tree/6bfcfe3fc32f401bdc48d12601cfd26f71422822/research/bsd)

We determine the kernel of each adjacent corestriction and every abstract
finite abelian group Aₙ by proving, for n ≥ 4,

  res(Aₙ₋₁) = 3 Aₙ,     res ∘ cor = [3],     ker(cor) = Aₙ[3].

## The norm and the dimension bound

The principal polarization identifies E with its dual. The Cassels–Tate
pairing is perfect on the finite 3-primary groups. Indeed its radicals on
the full Tate–Shafarevich groups are the maximal divisible subgroups,
and the finite 3-primary groups pair trivially with all other primary
components. Restriction and corestriction are adjoint for this pairing.
Consequently cor : Aₙ → Aₙ₋₁ is surjective because restriction is
injective. In cohomology res ∘ cor is the relative norm. If g generates
Gal(Kₙ/ℚ) and τ = g^(3^(n−1)), its image is therefore res(Aₙ₋₁).
[Poonen–Stoll, §1](https://arxiv.org/abs/math/9911267)
[Tan–Trihan–Tsoi, §4.3.2](https://arxiv.org/abs/2301.09073)

Set V = Aₙ/3Aₙ, and suppose by induction that
dim(Aₙ₋₁/3Aₙ₋₁) = qₙ₋₁. The induction starts with A₃ = 0.
The map from V to Aₙ/res(Aₙ₋₁) is surjective since that quotient is
killed by 3. Its kernel is an image of Aₙ₋₁/3Aₙ₋₁. Thus

  dim V ≤ qₙ + qₙ₋₁ = 3^(n−1) − 9 < 3^(n−1).

The endomorphism g−1 on V is nilpotent because g has 3-power order.
Its nilpotence index is at most dim V. In characteristic 3 we have
g^(3^(n−1)) = 1 + (g−1)^(3^(n−1)). Hence τ acts as the identity on V.
On Aₙ write u = τ−1. Its image lies in 3Aₙ, which is contained in
res(Aₙ₋₁). The relative Galois action fixes the latter group, so
u² = 0 and 3u = 0. The cubic norm 1+τ+τ² is then [3], by expansion
as 3+3u+u². Its image is 3Aₙ, giving res(Aₙ₋₁)=3Aₙ and completing
the dimension induction. Its kernel is Aₙ[3], and injectivity of
res makes this the kernel of cor. Composing the adjacent maps gives
res(Aₘ) = 3^(n−m) Aₙ inside Aₙ for all n ≥ m ≥ 3.

## Elementary divisors and the direct limit

Define mₖ = qₖ−qₖ₋₁ for k ≥ 4. Explicitly

  mₖ = (3^(k−1)+9)/2 for even k,
  mₖ = (3^(k−1)−9)/2 for odd k.

The number of cyclic factors in Aₙ of order at least 3ʲ is
dim(3^(j−1)Aₙ/3ʲAₙ) = qₙ₋ⱼ₊₁, for 1 ≤ j ≤ n−3. Consequently

  Aₙ ≃ ⊕_(k=4)^n (ℤ/3^(n−k+1)ℤ)^mₖ.

These multiplicities are even, as also follows from the alternating
Cassels–Tate pairing. For example the elementary divisors in degrees
81, 243 and 729 are respectively

  (ℤ/3ℤ)^18,
  (ℤ/3ℤ)^36 ⊕ (ℤ/9ℤ)^18,
  (ℤ/3ℤ)^126 ⊕ (ℤ/9ℤ)^36 ⊕ (ℤ/27ℤ)^18.

Each Aₙ is in the image of multiplication by 3 in Aₙ₊₁ under the
restriction identification. The direct limit under restriction is
therefore a countable divisible 3-primary group. Its 3-torsion has
countably infinite dimension since the dimensions qₙ tend to infinity.
By the structure of divisible abelian groups, this direct limit is
a direct sum of countably infinitely many copies of ℚ₃/ℤ₃.

The decompositions can be chosen compatibly with both maps. Lift a
chosen generator of each order 3^a summand at level n−1 through cor.
Its lift has order 3^(a+1), since its triple is the restriction of
the original generator. The lifted summands are independent. Applying
cor to a relation first makes the coefficients divisible by the
respective 3^a, and the resulting order-3 multiples of the lifts are
the restrictions of the independent order-3 elements below. Their sum
contains res(Aₙ₋₁). Choose a complement to its 3-torsion inside Aₙ[3]
to supply the new order-3 summands. Corestriction is then reduction on
the earlier summands and zero on the new ones. Restriction multiplies
by 3 on the matching summands.

## Finite-level Selmer groups and the mod-3 Fitting ideal

For n ≥ 3 the Mordell–Weil group is free of rank 14. The Kummer
sequence for the 3-primary Selmer group has divisible kernel
(ℚ₃/ℤ₃)^14, so it splits as a sequence of abelian groups.
The inclusion E[3^r] → E[3^∞] identifies Sel_(3^r)(E/Kₙ) with
the 3^r-torsion of the latter Selmer group by the vanishing of
E(Kₙ)[3^∞] and compatibility of the local Kummer conditions.
In particular

  Sel_(3^r)(E/Kₙ) ≃ (ℤ/3^rℤ)^14 ⊕
    ⊕_(k=4)^n (ℤ/3^min(r,n−k+1)ℤ)^mₖ.

Write Xₙ for the Pontryagin dual of Sel_(3^∞)(E/Kₙ). As a module over
Rₙ = 𝔽₃[Gal(Kₙ/ℚ)] ≃ 𝔽₃[T]/(T^(3ⁿ)), the reduction Xₙ/3Xₙ has
𝔽₃-dimension 14+qₙ. For any finite Rₙ-module of dimension d, its
initial Fitting ideal is (T^d). Indeed the module is a sum of cyclic
modules Rₙ/(T^a), and their dimensions add while their Fitting ideals
multiply. The first nonzero degree of Θₙ(1+T) modulo 3 in the earlier
modular symbol calculation is exactly λₙ = 14+qₙ. It follows that

  Fitt_(Rₙ)(Xₙ/3Xₙ) = (Θₙ mod 3)   for every n ≥ 3.

The Lean declarations below check the norm argument on the actual
quotient A/3A, the arithmetic behind the dimension bound, and the first
elementary divisors. The two complex central derivative vanishings in
the earlier work remain open here.
-/

namespace LeftToSolve.BSD

theorem cubicTraceEqTriple {A : Type*} [AddCommGroup A] (τ : AddMonoid.End A)
    (identityModThree : ∀ x, ∃ y, τ x - x = (3 : ℕ) • y)
    (fixesTriples : ∀ y, τ ((3 : ℕ) • y) = (3 : ℕ) • y) (x : A) :
    x + τ x + τ (τ x) = (3 : ℕ) • x := by
  obtain ⟨y, hy⟩ := identityModThree x
  have fixed : τ (τ x - x) = τ x - x := by rw [hy, fixesTriples]
  rw [map_sub] at fixed
  have second := sub_eq_iff_eq_add.mp fixed
  have triple : (3 : ℕ) • τ x = (3 : ℕ) • x := by
    rw [← map_nsmul, fixesTriples]
  calc
    x + τ x + τ (τ x) = (3 : ℕ) • τ x := by rw [second]; abel
    _ = (3 : ℕ) • x := triple

theorem cyclicPowerIsOneInSmallDimension {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [Module.Finite (ZMod 3) V] (g : Module.End (ZMod 3) V)
    (m n : ℕ) (order : g ^ ((3 : ℕ) ^ n) = 1)
    (dimension : Module.finrank (ZMod 3) V ≤ 3 ^ m) : g ^ ((3 : ℕ) ^ m) = 1 := by
  have threeZero : (3 : Module.End (ZMod 3) V) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) (Module.End (ZMod 3) V)) 3]
    have h : (3 : ZMod 3) = 0 := by decide
    rw [h, map_zero]
  have cube (f : Module.End (ZMod 3) V) : (f - 1) ^ 3 = f ^ 3 - 1 := by
    calc
      _ = f ^ 3 - 1 + (3 : Module.End (ZMod 3) V) * (f - f^2) := by noncomm_ring
      _ = _ := by rw [threeZero, zero_mul, add_zero]
  have frobenius (k : ℕ) : (g - 1) ^ ((3 : ℕ) ^ k) = g ^ ((3 : ℕ) ^ k) - 1 := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ (3 : ℕ), pow_mul, ih, cube]
  have nilpotent : IsNilpotent (g - 1) := ⟨3 ^ n, by rw [frobenius, order, sub_self]⟩
  have bound : (g - 1) ^ Module.finrank (ZMod 3) V = 0 := by
    have cayleyHamilton := LinearMap.aeval_self_charpoly (g - 1)
    simpa only [nilpotent.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X]
      using cayleyHamilton
  have vanish := pow_eq_zero_of_le dimension bound
  rwa [frobenius, sub_eq_zero] at vanish

private def modThreeEnd {A : Type*} [AddCommGroup A] (g : AddMonoid.End A) :
    Module.End (ZMod 3) (ModN A 3) := by
  let P := LinearMap.range (LinearMap.lsmul ℤ A (3 : ℤ))
  have preserve : P ≤ P.comap g.toIntLinearMap := by
    rintro _ ⟨x, rfl⟩
    refine ⟨g x, ?_⟩
    change (3 : ℤ) • g x = g ((3 : ℤ) • x)
    exact (map_zsmul g 3 x).symm
  let reduced : ModN A 3 →ₗ[ℤ] ModN A 3 := P.mapQ P g.toIntLinearMap preserve
  exact reduced.toAddMonoidHom.toZModLinearMap 3

private theorem modThreeEnd_apply {A : Type*} [AddCommGroup A]
    (g : AddMonoid.End A) (x : A) :
    modThreeEnd g (ModN.mkQ 3 x) = ModN.mkQ 3 (g x) := by
  rfl

private theorem modThreeEnd_pow_apply {A : Type*} [AddCommGroup A]
    (g : AddMonoid.End A) (k : ℕ) (x : A) :
    (modThreeEnd g ^ k) (ModN.mkQ 3 x) = ModN.mkQ 3 ((g ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change (modThreeEnd g ^ k) (modThreeEnd g (ModN.mkQ 3 x)) = ModN.mkQ 3 ((g ^ k) (g x))
    rw [modThreeEnd_apply, ih]

set_option maxHeartbeats 600000 in
theorem cubicTraceEqTripleOfQuotientDimension {A : Type*} [AddCommGroup A] [Finite A]
    (g : AddMonoid.End A) (n : ℕ) (order : g ^ ((3 : ℕ) ^ (n + 1)) = 1)
    (dimension : Module.finrank (ZMod 3) (ModN A 3) ≤ 3 ^ n)
    (fixesTriples : ∀ y, (g ^ ((3 : ℕ) ^ n)) ((3 : ℕ) • y) = (3 : ℕ) • y)
    (x : A) : x + (g ^ ((3 : ℕ) ^ n)) x + (g ^ ((3 : ℕ) ^ n)) ((g ^ ((3 : ℕ) ^ n)) x) =
      (3 : ℕ) • x := by
  have reduceSurjective : Function.Surjective (ModN.mkQ 3 : A →+ ModN A 3) :=
    Submodule.mkQ_surjective _
  let : Finite (ModN A 3) := Finite.of_surjective _ reduceSurjective
  have orderMod : modThreeEnd g ^ ((3 : ℕ) ^ (n + 1)) = 1 := by
    apply LinearMap.ext
    intro v
    obtain ⟨y, rfl⟩ := reduceSurjective v
    rw [modThreeEnd_pow_apply, order]
    rfl
  have identityMod := cyclicPowerIsOneInSmallDimension (modThreeEnd g) n (n + 1) orderMod dimension
  apply cubicTraceEqTriple (g ^ ((3 : ℕ) ^ n)) _ fixesTriples x
  intro y
  have vanish : ModN.mkQ 3 ((g ^ ((3 : ℕ) ^ n)) y - y) = 0 := by
    rw [map_sub, ← modThreeEnd_pow_apply, identityMod]
    simp
  change Submodule.Quotient.mk (p := LinearMap.range (LinearMap.lsmul ℤ A (3 : ℤ))) _ = 0
    at vanish
  rw [Submodule.Quotient.mk_eq_zero] at vanish
  obtain ⟨z, hz⟩ := vanish
  exact ⟨z, by simpa only [LinearMap.lsmul_apply, ofNat_zsmul] using hz.symm⟩

theorem successiveShaIncrements (n : ℕ) (qPrev qNext : ℤ)
    (prev : 4 * qPrev = (3 : ℤ)^n - (if n % 2 = 0 then 9 else 27))
    (next : 4 * qNext = (3 : ℤ)^(n + 1) - (if (n + 1) % 2 = 0 then 9 else 27)) :
    qPrev + qNext = (3 : ℤ)^n - 9 ∧
      2 * (qNext - qPrev) = (3 : ℤ)^n + (if (n + 1) % 2 = 0 then 9 else -9) := by
  by_cases h : n % 2 = 0
  · have ho : (n + 1) % 2 ≠ 0 := by omega
    simp only [h, ho, if_true, if_false, pow_succ (3 : ℤ)] at prev next ⊢
    constructor <;> omega
  · have he : (n + 1) % 2 = 0 := by omega
    simp only [h, he, if_true, if_false, pow_succ (3 : ℤ)] at prev next ⊢
    constructor <;> omega

private def shaIncrement (n : ℕ) : ℤ :=
  ((3 : ℤ)^n - (if n % 2 = 0 then 9 else 27)) / 4

private def cyclicShaMultiplicities (n : ℕ) : List ℤ :=
  (List.range (n - 3)).map fun j ↦ shaIncrement (n - j) - shaIncrement (n - j - 1)

theorem firstShaDecompositions234446 :
    cyclicShaMultiplicities 4 = [18] ∧ cyclicShaMultiplicities 5 = [36,18] ∧
    cyclicShaMultiplicities 6 = [126,36,18] ∧
    cyclicShaMultiplicities 7 = [360,126,36,18] := by decide

#print axioms cubicTraceEqTriple
#print axioms cyclicPowerIsOneInSmallDimension
#print axioms cubicTraceEqTripleOfQuotientDimension
#print axioms successiveShaIncrements
#print axioms firstShaDecompositions234446

end LeftToSolve.BSD
