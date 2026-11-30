import Mathlib

/-!
# Generating set for the abelianization of the mod p commutator subgroup of a free group

Source: https://mathoverflow.net/questions/87509
Credit: @synrize

Let `F_n` be the free group on `n` letters and fix a prime `p >= 2`.  Write `K_{n,p}` for the
kernel of the map `F_n -> H_1(F_n; Z/p)` and `V_{n,p} = H_1(K_{n,p}; Q)`, and for an element
`x` of `K_{n,p}` let `[x]_{n,p}` be the corresponding element of `V_{n,p}`.  An element of
`F_n` is primitive if it belongs to some free basis of `F_n`.  Since `x^p` lies in `K_{n,p}`
for every `x` in `F_n`, the source considers the set

`S_{n,p} = { [x^p]_{n,p} : x in F_n primitive }`

and asks whether `S_{n,p}` spans the `Q`-vector space `V_{n,p}`.  The source states the guess
that the answer is no, and this guess is the proposition formalised below: for every `n >= 2`
and every prime `p`, the set `S_{n,p}` does not span `V_{n,p}`.

For `n = 1` the answer is yes: then `F_1` is infinite cyclic, `V_{1,p}` is one dimensional and
the class of `x^p` is nonzero, so `S_{1,p}` consists of a nonzero vector.  Hence the
restriction to `n >= 2` is the range in which the source's guess is made; both `n` and `p` are
universally quantified, as the source poses the question for general `n` and general prime `p`.

The space `V_{n,p} = H_1(K_{n,p}; Q)` is encoded as the quotient of the free `Q`-vector space
on the group `K_{n,p}` by the relations `e_(xy) = e_x + e_y`; this quotient is the abelian
group `K_{n,p}` abelianised and then tensored with `Q`, that is `H_1(K_{n,p}; Q)`.  Primitive
elements are encoded as images of the standard generators under automorphisms of `F_n`.
-/

namespace OMA.S_mo_87509

/-- The map `F_n -> H_1(F_n; Z/p) = (Z/p)^n` sending the `i`-th generator to the `i`-th
standard basis vector. -/
noncomputable def modP (n p : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ZMod p) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i (1 : ZMod p))

/-- The subgroup `K_{n,p}` of `F_n`: the kernel of the reduction modulo `p` of the
abelianization, that is, the kernel of `F_n -> H_1(F_n; Z/p)`. -/
noncomputable abbrev K (n p : ℕ) : Subgroup (FreeGroup (Fin n)) := (modP n p).ker

/-- The relations `e_(xy) = e_x + e_y` that pass from the free `Q`-vector space on `K_{n,p}`
to the abelianization of `K_{n,p}` tensored with `Q`. -/
noncomputable def rel (n p : ℕ) : Submodule ℚ ((↥(K n p)) →₀ ℚ) :=
  Submodule.span ℚ
    {f | ∃ x y : ↥(K n p),
        f = Finsupp.single (x * y) (1 : ℚ) - Finsupp.single x 1 - Finsupp.single y 1}

/-- The `Q`-vector space `V_{n,p} = H_1(K_{n,p}; Q)`, realised as the abelianization of
`K_{n,p}` tensored with `Q`. -/
noncomputable abbrev H1 (n p : ℕ) : Type := ((↥(K n p)) →₀ ℚ) ⧸ rel n p

/-- The element `[y]_{n,p}` of `V_{n,p}` attached to an element `y` of `K_{n,p}`. -/
noncomputable def cls (n p : ℕ) (y : ↥(K n p)) : H1 n p :=
  Submodule.Quotient.mk (Finsupp.single y (1 : ℚ))

/-- An element of `F_n` is primitive if it belongs to some free basis of `F_n`, equivalently
if it is the image of a standard generator under an automorphism of `F_n`. -/
def IsPrimitive {n : ℕ} (x : FreeGroup (Fin n)) : Prop :=
  ∃ (σ : MulAut (FreeGroup (Fin n))) (i : Fin n), σ (FreeGroup.of i) = x

/-- The set `S_{n,p}` of classes `[x^p]_{n,p}` for primitive elements `x` of `F_n`.  The
elements `x^p` are placed in `K_{n,p}` using that the `p`-th power of any element of the
target of `modP` is trivial. -/
noncomputable def S (n p : ℕ) : Set (H1 n p) :=
  {t | ∃ x : FreeGroup (Fin n), IsPrimitive x ∧
      t = cls n p ⟨x ^ p, by
        show modP n p (x ^ p) = 1
        rw [map_pow]
        have h : p • (modP n p x).toAdd = 0 := by
          ext i
          simp [Pi.smul_apply, nsmul_eq_mul]
        rw [show (modP n p x) ^ p = Multiplicative.ofAdd (p • (modP n p x).toAdd) from rfl, h]
        rfl⟩}

/-- The question of MathOverflow 87509, with the guess of the source: for every `n >= 2` and
every prime `p`, the set `S_{n,p}` does not span `V_{n,p}` over `Q`. -/
theorem main :
    ∀ (n p : ℕ), 2 ≤ n → p.Prime → Submodule.span ℚ (S n p) ≠ ⊤ := by
  sorry

end OMA.S_mo_87509
