import Mathlib

/-!
# Borel–Weil–Bott theorem and tensor product

Source: https://mathoverflow.net/questions/392495

Let `G = SL(2)` over a field `k` of characteristic `0`, and let `V_n = Sym^n(k^2)` be the
`(n + 1)`-dimensional irreducible representation of `G`. Via evaluation at `t = 0`, `V_n` becomes a
representation of `G(O) = SL_2(k[[t]])` and hence defines a `G(K)`-equivariant vector bundle `E_n`
of rank `n + 1` on the affine Grassmannian `Gr_G = G(K)/G(O)`.

By the loop-group Borel–Weil–Bott / Garland–Lepowsky / Kumar–Teleman theorem, the cohomology
`H^i(Gr_G, E_n)` (together with the cup product induced by the `G`-equivariant symmetric
multiplication `E_m ⊗ E_n → E_{m + n}`) is canonically identified via pullback along
`Gr_G → BG(O)` with the relative continuous Lie algebra cohomology
`H^i(g_O, g; V_n) = H^i_cont(t · sl_2[[t]], V_n)^{sl_2}` of the pro-algebraic Lie algebra
`g_O = sl_2[[t]]` relative to `g = sl_2` (with pro-unipotent radical `u_O = t · sl_2[[t]]`).

We formalize:
1. The standard basis of `sl_2` and `u_O = t · sl_2[[t]]`, the `(n + 1)`-dimensional irreducible
   `sl_2`-representation `V k n = Sym^n(k^2)`, and the `sl_2`-equivariant product
   `symProd : V k m →ₗ[k] V k n →ₗ[k] V k (m + n)`.
2. The continuous `sl_2`-invariant Chevalley–Eilenberg cochain complex of `u_O` with coefficients
   in `V k n`, its cohomology vector spaces `GrCohom k i n`, and the cup product on cochains
   `cupRaw` induced by `symProd`.
3. `main`: over every field `k` of characteristic `0`:
   - `V k n` is `(n + 1)`-dimensional and irreducible as an `sl_2`-module;
   - `d ∘ d = 0` on invariant cochains;
   - Borel–Weil–Bott: `finrank k (GrCohom k i n) = if n = 2 * i then 1 else 0`;
   - For all `i j m n`, `cupRaw` descends to a bilinear map
     `μ : GrCohom k i m →ₗ[k] GrCohom k j n →ₗ[k] GrCohom k (i + j) (m + n)`;
   - Affirmative answer to MO 392495: for all `m > 0` and `n > 0`, `μ = 0`;
   - Non-vacuity contrast: when `(m = 0, i = 0, n = 2 * j)` or `(n = 0, j = 0, m = 2 * i)`,
     `μ ≠ 0`.
-/

namespace OMA.S_mo_392495

/-- Standard Chevalley basis `{e, h, f}` of `sl_2`. -/
inductive Sl2Gen : Type
  | e
  | h
  | f
  deriving DecidableEq

/-- Equivalence between `Fin 3` and `Sl2Gen`. -/
def sl2GenEquivFin3 : Fin 3 ≃ Sl2Gen where
  toFun
    | ⟨0, _⟩ => .e
    | ⟨1, _⟩ => .h
    | ⟨2, _⟩ => .f
  invFun
    | .e => 0
    | .h => 1
    | .f => 2
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  right_inv
    | .e => rfl
    | .h => rfl
    | .f => rfl

instance : Fintype Sl2Gen := Fintype.ofEquiv (Fin 3) sl2GenEquivFin3

/-- Structure constants of `sl_2`: `[a, b] = ∑_c sl2Coeff a b c • c`. -/
def sl2Coeff (a b c : Sl2Gen) : ℤ :=
  match a, b, c with
  | .h, .e, .e => 2
  | .e, .h, .e => -2
  | .h, .f, .f => -2
  | .f, .h, .f => 2
  | .e, .f, .h => 1
  | .f, .e, .h => -1
  | _, _, _ => 0

/-- Basis element `(a, r)` of `u_O = t · sl_2[t]`, representing `a ⊗ t^(r + 1)`. -/
abbrev LoopGen : Type := Sl2Gen × ℕ

/-- The `(n + 1)`-dimensional representation `V_n = Sym^n(k^2)`, where coordinate `j` is the
coefficient of `X^(n - j) Y^j`. -/
abbrev V (k : Type) (n : ℕ) : Type := Fin (n + 1) → k

/-- Action of a Chevalley generator `X ∈ {e, h, f}` on `V k n`. -/
def vAct (k : Type) [Field k] (n : ℕ) (X : Sl2Gen) (u : V k n) : V k n :=
  match X with
  | .e => fun j =>
      if h : j.1 + 1 < n + 1 then ((j.1 + 1 : ℕ) : k) * u ⟨j.1 + 1, h⟩ else 0
  | .h => fun j => (((n : ℤ) - 2 * (j.1 : ℤ)) : k) * u j
  | .f => fun j =>
      if h : 0 < j.1 then
        ((n + 1 - j.1 : ℕ) : k) * u ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) j.2⟩
      else 0

/-- Irreducibility of `V k n` as an `sl_2`-module. -/
def IsSimpleSl2 (k : Type) [Field k] (n : ℕ) : Prop :=
  ∀ S : Submodule k (V k n),
    (∀ X : Sl2Gen, ∀ u ∈ S, vAct k n X u ∈ S) → S = ⊥ ∨ S = ⊤

/-- The canonical `SL_2`-equivariant symmetric multiplication `V_m × V_n → V_{m + n}`. -/
def symProd (k : Type) [Field k] (m n : ℕ) (u : V k m) (v : V k n) : V k (m + n) :=
  fun c => ∑ a : Fin (m + 1), ∑ b : Fin (n + 1), if a.1 + b.1 = c.1 then u a * v b else 0

/-- Raw degree-`i` cochains on `u_O` with values in `V k n`. -/
abbrev RawCochain (k : Type) (i n : ℕ) : Type := (Fin i → LoopGen) → V k n

/-- Alternating property for a raw cochain. -/
def IsAlternating {k : Type} [Field k] {i n : ℕ} (ω : RawCochain k i n) : Prop :=
  (∀ (x : Fin i → LoopGen) (σ : Equiv.Perm (Fin i)),
    ω (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : k) • ω x) ∧
  (∀ (x : Fin i → LoopGen) (a b : Fin i), a ≠ b → x a = x b → ω x = 0)

/-- Continuity on the pro-Lie algebra `u_O = t · sl_2[[t]]`: factors through `u_O / t^(N + 1)`. -/
def IsContinuous {k : Type} [Field k] {i n : ℕ} (ω : RawCochain k i n) : Prop :=
  ∃ N : ℕ, ∀ x : Fin i → LoopGen, (∃ p : Fin i, N ≤ (x p).2) → ω x = 0

/-- Adjoint `sl_2`-action on the arguments of a raw cochain:
`(argAct X ω)(x) = ∑_p ω(x[p ↦ [X, x_p]])`. -/
def argAct {k : Type} [Field k] {i n : ℕ} (X : Sl2Gen) (ω : RawCochain k i n) :
    RawCochain k i n :=
  fun x => ∑ p : Fin i, ∑ c : Sl2Gen,
    (sl2Coeff X (x p).1 c : k) • ω (Function.update x p (c, (x p).2))

/-- `sl_2`-invariance (`sl_2`-equivariance as a map `Λ^i(u_O) → V_n`). -/
def IsSl2Invariant {k : Type} [Field k] {i n : ℕ} (ω : RawCochain k i n) : Prop :=
  ∀ (X : Sl2Gen) (x : Fin i → LoopGen), vAct k n X (ω x) = argAct X ω x

/-- A continuous alternating `sl_2`-invariant cochain in `C^i_cont(u_O, V_n)^{sl_2}`. -/
def IsInvCochain {k : Type} [Field k] {i n : ℕ} (ω : RawCochain k i n) : Prop :=
  IsAlternating ω ∧ IsContinuous ω ∧ IsSl2Invariant ω

/-- Chevalley–Eilenberg differential `d : C^i → C^{i + 1}` (trivial `u_O`-action on `V_n`). -/
def ceDiffRaw {k : Type} [Field k] {i n : ℕ} (ω : RawCochain k i n) : RawCochain k (i + 1) n :=
  match i with
  | 0 => 0
  | m + 1 => fun x =>
      ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1),
        if p.1 ≤ q'.1 then
          ((-1 : k) ^ (p.1 + q'.1 + 1)) •
            ∑ c : Sl2Gen,
              (sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) •
                ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
                  (fun t => x (p.succAbove (q'.succAbove t))))
        else 0

/-- `(i, j)`-shuffle predicate on permutations of `Fin (i + j)`. -/
abbrev IsShuffle (i j : ℕ) (σ : Equiv.Perm (Fin (i + j))) : Prop :=
  (∀ a b : Fin i, a < b → σ (Fin.castAdd j a) < σ (Fin.castAdd j b)) ∧
  (∀ a b : Fin j, a < b → σ (Fin.natAdd i a) < σ (Fin.natAdd i b))

/-- Cochain-level Chevalley–Eilenberg cup product induced by `symProd : V_m × V_n → V_{m + n}`. -/
def cupRaw {k : Type} [Field k] {i j m n : ℕ}
    (ω : RawCochain k i m) (η : RawCochain k j n) : RawCochain k (i + j) (m + n) :=
  fun x =>
    ∑ σ : Equiv.Perm (Fin (i + j)),
      if IsShuffle i j σ then
        ((Equiv.Perm.sign σ : ℤ) : k) •
          symProd k m n (ω (fun a => x (σ (Fin.castAdd j a))))
            (η (fun b => x (σ (Fin.natAdd i b))))
      else 0

/-- Invariant cocycle predicate in `C^i_cont(u_O, V_n)^{sl_2}`. -/
def IsCocycle {k : Type} [Field k] {i n : ℕ} (ω : RawCochain k i n) : Prop :=
  IsInvCochain ω ∧ ceDiffRaw ω = 0

/-- Invariant coboundary predicate in `C^i_cont(u_O, V_n)^{sl_2}`. -/
def IsCoboundary {k : Type} [Field k] {n : ℕ} : ∀ {i : ℕ}, RawCochain k i n → Prop
  | 0, ω => ω = 0
  | _ + 1, ω => ∃ η, IsInvCochain η ∧ ceDiffRaw η = ω

/-- Cocycle subspace `Z^i_cont(u_O, V_n)^{sl_2}`. -/
noncomputable def cocycleSpace (k : Type) [Field k] (i n : ℕ) :
    Submodule k (RawCochain k i n) :=
  Submodule.span k {ω : RawCochain k i n | IsCocycle ω}

/-- Coboundary subspace `B^i_cont(u_O, V_n)^{sl_2}`. -/
noncomputable def coboundarySpace (k : Type) [Field k] (i n : ℕ) :
    Submodule k (RawCochain k i n) :=
  Submodule.span k {ω : RawCochain k i n | IsCoboundary ω}

/-- Cohomology vector space `H^i(Gr_G, E_n) ≅ H^i_cont(t · sl_2[[t]], V_n)^{sl_2}`. -/
abbrev GrCohom (k : Type) [Field k] (i n : ℕ) : Type :=
  cocycleSpace k i n ⧸ (coboundarySpace k i n).comap (cocycleSpace k i n).subtype

/-- Cohomology class of an invariant cocycle. -/
noncomputable def cohomClass {k : Type} [Field k] {i n : ℕ}
    (ω : RawCochain k i n) (hω : IsCocycle ω) : GrCohom k i n :=
  Submodule.Quotient.mk ⟨ω, Submodule.subset_span hω⟩

/-- Main theorem resolving MO 392495: over any characteristic-`0` field `k`,
(1) `V_n` is `(n + 1)`-dimensional and irreducible;
(2) `ceDiffRaw` squares to `0` on invariant cochains;
(3) Borel–Weil–Bott: `dim_k H^i(Gr_G, E_n) = 1` for `n = 2 * i` and `0` otherwise;
(4) `cupRaw` induces a bilinear product
    `μ : H^i(Gr_G, E_m) →ₗ H^j(Gr_G, E_n) →ₗ H^{i+j}(Gr_G, E_{m+n})`;
(5) for all `m > 0` and `n > 0`, the induced map `μ` is identically zero;
(6) when `m = 0, i = 0, n = 2 * j` or `n = 0, j = 0, m = 2 * i`, `μ` is non-zero. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
      (∀ n : ℕ, Module.finrank k (V k n) = n + 1 ∧ IsSimpleSl2 k n) ∧
      (∀ (i n : ℕ) (ω : RawCochain k i n), IsInvCochain ω → ceDiffRaw (ceDiffRaw ω) = 0) ∧
      (∀ i n : ℕ, Module.finrank k (GrCohom k i n) = if n = 2 * i then 1 else 0) ∧
      (∀ i j m n : ℕ,
        ∃ μ : GrCohom k i m →ₗ[k] GrCohom k j n →ₗ[k] GrCohom k (i + j) (m + n),
          (∀ (ω : RawCochain k i m) (hω : IsCocycle ω)
             (η : RawCochain k j n) (hη : IsCocycle η),
            ∃ hcup : IsCocycle (cupRaw ω η),
              μ (cohomClass ω hω) (cohomClass η hη) = cohomClass (cupRaw ω η) hcup) ∧
          (0 < m → 0 < n → μ = 0) ∧
          (((m = 0 ∧ i = 0 ∧ n = 2 * j) ∨ (n = 0 ∧ j = 0 ∧ m = 2 * i)) → μ ≠ 0)) := by
  sorry

end OMA.S_mo_392495
