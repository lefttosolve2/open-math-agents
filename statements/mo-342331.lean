import Mathlib

/-!
# When are extensions of algebraically good groups algebraically good?

Source: https://mathoverflow.net/questions/342331

We formalize the pro-algebraic completion `G^{alg}` of a discrete group `G` over a field `k`
via its coordinate Hopf algebra of representative functions `IsRepFun k`, its Hochschild
rational cohomology `AlgCohomology` (computed by the representative bar subcomplex), the
canonical comparison morphism `algToGroupCohomology : H^{n+1}(G^{alg}, V) → H^{n+1}(G, V)`,
and the notion `IsAlgebraicallyGood k G`.

Following the standard setting of Katzarkov–Pantev–Toën and Pridham, we work over an
arbitrary field `k` of characteristic zero and formalize Questions 2 and 3 of MO 342331.
-/

namespace OMA.S_mo_342331

/-- Right translation of a function `f : G → k` by `a : G`. -/
def rightTranslate {k G : Type*} [Group G] (a : G) (f : G → k) : G → k :=
  fun g => f (g * a)

/-- A function `f : G → k` is a representative function (an element of the coordinate Hopf
algebra `O(G^{alg})` of the pro-algebraic completion of `G` over `k`) if its right translates
span a finite-dimensional `k`-subspace of `G → k`. -/
def IsRepFun (k : Type*) [Field k] {G : Type*} [Group G] (f : G → k) : Prop :=
  FiniteDimensional k (Submodule.span k (Set.range (fun a : G => rightTranslate a f)))

/-- Inhomogeneous `n`-cochains on a discrete group `G` with values in `V`. -/
abbrev Cochain (G V : Type*) (n : ℕ) : Type _ :=
  (Fin n → G) → V

/-- Inner face map multiplying adjacent entries `i` and `i + 1` of an `(n + 1)`-tuple. -/
def faceMul {G : Type*} [Group G] {n : ℕ} (i : Fin n) (g : Fin (n + 1) → G) : Fin n → G :=
  fun j =>
    if j.val < i.val then g j.castSucc
    else if j.val = i.val then g i.castSucc * g i.succ
    else g j.succ

/-- Standard inhomogeneous group cohomology differential `d^n : C^n(G, V) → C^{n+1}(G, V)`. -/
def cochainDiff {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) :
    Cochain G V n →ₗ[k] Cochain G V (n + 1) :=
  LinearMap.pi (fun g : Fin (n + 1) → G =>
    (ρ (g 0)).comp (LinearMap.proj (fun j : Fin n => g j.succ))) +
  ∑ i : Fin n,
    ((-1 : k) ^ (i.val + 1)) •
      LinearMap.pi (fun g : Fin (n + 1) → G => LinearMap.proj (faceMul i g)) +
  ((-1 : k) ^ (n + 1)) •
    LinearMap.pi (fun g : Fin (n + 1) → G => LinearMap.proj (fun j : Fin n => g j.castSucc))

/-- Representative `n`-cochains `C^n(G^{alg}, V) ⊆ C^n(G, V)`, isomorphic to
`V ⊗_k O(G^{alg})^{⊗ n}` as the Hochschild cochain complex of the affine group scheme
`G^{alg} = Spec(O(G^{alg}))`. -/
def AlgCochain (k : Type*) [Field k] (G V : Type*) [Group G] [AddCommGroup V] [Module k V]
    (n : ℕ) : Submodule k (Cochain G V n) :=
  Submodule.span k
    {c : Cochain G V n |
      ∃ (f : Fin n → G → k) (v : V),
        (∀ i : Fin n, IsRepFun k (f i)) ∧
        c = fun g => (∏ i : Fin n, f i (g i)) • v}

/-- Discrete group `n`-cocycles `Z^n(G, V)`. -/
def GroupCocycle {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) : Submodule k (Cochain G V n) :=
  LinearMap.ker (cochainDiff ρ n)

/-- Discrete group `(n + 1)`-coboundaries inside `Z^{n+1}(G, V)`. -/
def GroupCoboundary {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) : Submodule k (GroupCocycle ρ (n + 1)) :=
  (LinearMap.range (cochainDiff ρ n)).comap (GroupCocycle ρ (n + 1)).subtype

/-- Discrete group cohomology `H^{n+1}(G, V) = Z^{n+1}(G, V) / B^{n+1}(G, V)`. -/
abbrev GroupCohomology {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) : Type _ :=
  GroupCocycle ρ (n + 1) ⧸ GroupCoboundary ρ n

/-- Representative (Hochschild) `n`-cocycles `Z^n(G^{alg}, V)`. -/
def AlgCocycle {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) : Submodule k (Cochain G V n) :=
  AlgCochain k G V n ⊓ GroupCocycle ρ n

/-- Representative `(n + 1)`-coboundaries inside `Z^{n+1}(G^{alg}, V)`. -/
def AlgCoboundary {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) : Submodule k (AlgCocycle ρ (n + 1)) :=
  (Submodule.map (cochainDiff ρ n) (AlgCochain k G V n)).comap (AlgCocycle ρ (n + 1)).subtype

/-- Pro-algebraic (Hochschild) cohomology `H^{n+1}(G^{alg}, V)`. -/
abbrev AlgCohomology {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) : Type _ :=
  AlgCocycle ρ (n + 1) ⧸ AlgCoboundary ρ n

/-- Canonical comparison morphism `s^* : H^{n+1}(G^{alg}, V) → H^{n+1}(G, V)`. -/
def algToGroupCohomology {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (n : ℕ) :
    AlgCohomology ρ n →ₗ[k] GroupCohomology ρ n :=
  Submodule.mapQ (AlgCoboundary ρ n) (GroupCoboundary ρ n)
    (Submodule.inclusion inf_le_right)
    (fun _ ⟨y, _, hy⟩ => ⟨y, hy⟩)

/-- A discrete group `G` is algebraically good over `k` if for every positive integer
`m = n + 1` and every finite-dimensional `G`-representation `V` over `k`, the canonical
map `s^* : H^{n+1}(G^{alg}, V) → H^{n+1}(G, V)` is an isomorphism. -/
def IsAlgebraicallyGood (k : Type) [Field k] (G : Type) [Group G] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (n : ℕ),
    Function.Bijective (algToGroupCohomology ρ n)

/-- A short exact sequence `1 → N → G → H → 1` of discrete groups. -/
def IsShortExact {N G H : Type*} [Group N] [Group G] [Group H]
    (ι : N →* G) (π : G →* H) : Prop :=
  Function.Injective ι ∧ Function.Surjective π ∧ ι.range = π.ker

/-- Necessary left-exactness condition for `1 → N^{alg} → G^{alg} → H^{alg} → 1` in the
category of pro-algebraic groups over `k`: the closed-immersion condition on
`ι^{alg} : N^{alg} → G^{alg}`, equivalently surjectivity of the restriction map
`ι^* : O(G^{alg}) → O(N^{alg})` on representative functions. -/
def IsProAlgLeftExact (k : Type) [Field k] {N G : Type} [Group N] [Group G]
    (ι : N →* G) : Prop :=
  ∀ f : N → k, IsRepFun k f → ∃ g : G → k, IsRepFun k g ∧ ∀ x : N, g (ι x) = f x

/-- Resolves Questions 2 and 3 of MathOverflow 342331 over any field `k` of characteristic
zero:
1. Question 2: there exists a short exact sequence `1 → N → G → H → 1` of discrete groups
   with `N` and `H` algebraically good, while `G` is not algebraically good.
2. Question 3: the pro-algebraic completion functor is not exact, because there exists a
   short exact sequence `1 → N → G → H → 1` whose induced map `N^{alg} → G^{alg}` fails to
   be a closed immersion (`ι^* : O(G^{alg}) → O(N^{alg})` is not surjective). -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
      (∃ (N G H : Type) (_ : Group N) (_ : Group G) (_ : Group H)
         (ι : N →* G) (π : G →* H),
         IsShortExact ι π ∧
         IsAlgebraicallyGood k N ∧
         IsAlgebraicallyGood k H ∧
         ¬ IsAlgebraicallyGood k G) ∧
      (∃ (N G H : Type) (_ : Group N) (_ : Group G) (_ : Group H)
         (ι : N →* G) (π : G →* H),
         IsShortExact ι π ∧ ¬ IsProAlgLeftExact k ι) := by
  sorry

end OMA.S_mo_342331
