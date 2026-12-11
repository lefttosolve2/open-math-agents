import Mathlib.Tactic.Ring

namespace OMA.S_mo_504538

/-!
# Formal Completion Along an Affine Closed Subscheme (mo-504538)

Let `X` be a scheme and `Z ↪ X` an affine closed subscheme with ideal sheaf `I`.
For the infinitesimal thickenings `Z_n = (Z, O_X / I^{n+1})`:
1. Cohomological vanishing on the affine scheme `Z = Z_0` propagates to every nilpotent
   thickening `Z_n`, ensuring surjectivity of `A_{n+1} = Γ(Z_{n+1}, O_{Z_{n+1}}) → A_n`.
2. For any inverse system of commutative rings `(A_n, π_n)` with surjective transitions,
   the inverse limit `A = lim_n A_n` has surjective projections `p_n : A → A_n`
   (`A / ker(p_n) ≅ A_n`), is separated (`⋂_n ker(p_n) = 0`), and is complete.
3. Under graded-multiplicative kernels and finite-type generation (e.g. `X` locally
   Noetherian or `Z` an effective Cartier divisor), `ker(p_0)^{k+1} ⊆ ker(p_k)`, `ker(p_n)`
   is finitely generated as an `A`-ideal, and for a principal (Cartier) generator `t`,
   `ker(p_n) = (t^{n+1})`.
4. When each transition kernel is square-zero, `u ∈ A` is a unit if and only if `p_0(u)` is
   a unit in `A_0`, identifying the open/unit locus of `Spf(A)` with that of `Z = Spec(A_0)`.
-/

/-- Abstract `H^0`–`H^1` exactness data for sheaves on a topological space `Z`. -/
structure CohomSystem (Obj : Type) (H0 H1 : Obj → Type) [∀ F, AddCommGroup (H1 F)] where
  IsSES : Obj → Obj → Obj → Prop
  mapH0 : ∀ {A B C}, IsSES A B C → H0 B → H0 C
  h0_surj_of_h1_zero : ∀ {A B C} (h : IsSES A B C),
    (∀ x : H1 A, x = 0) → ∀ c : H0 C, ∃ b : H0 B, mapH0 h b = c
  h1_exact : ∀ {A B C}, IsSES A B C →
    (∀ x : H1 A, x = 0) → (∀ z : H1 C, z = 0) → ∀ y : H1 B, y = 0

/-- A sheaf `F` has a finite filtration of length `n` whose successive quotients satisfy `P`
(modeling quasi-coherent `O_{Z_n}`-modules filtered by `I^k F / I^{k+1} F`). -/
inductive HasFiltration {Obj : Type} {H0 H1 : Obj → Type} [∀ F, AddCommGroup (H1 F)]
    (CS : CohomSystem Obj H0 H1) (P : Obj → Prop) : Nat → Obj → Prop
  | zero {F} : P F → HasFiltration CS P 0 F
  | succ {n K E Q} : CS.IsSES K E Q → P K → HasFiltration CS P n Q → HasFiltration CS P (n + 1) E

/-- Part 1 (Serre-Chevalley thickening step):
If `H^1` vanishes on `Z_0`-modules (`P`), then `H^1` vanishes on every finitely filtered
`Z_n`-module, and for every short exact sequence `0 → K → E → Q → 0` with `K` finitely
filtered (in particular `0 → I^{n+1}/I^{n+2} → O_{Z_{n+1}} → O_{Z_n} → 0`), global sections
`H^0(E) → H^0(Q)` are surjective. -/
def Part1 : Prop :=
  ∀ (Obj : Type) (H0 H1 : Obj → Type) [∀ F, AddCommGroup (H1 F)]
    (CS : CohomSystem Obj H0 H1) (P : Obj → Prop),
    (∀ F, P F → ∀ x : H1 F, x = 0) →
    (∀ n F, HasFiltration CS P n F → ∀ x : H1 F, x = 0) ∧
    (∀ n K E Q (h : CS.IsSES K E Q),
      HasFiltration CS P n K → ∀ q : H0 Q, ∃ e : H0 E, CS.mapH0 h e = q)

/-- An inverse system of commutative rings `(R n, π n : R (n+1) → R n)`. -/
structure InvRingSys (R : Nat → Type) [∀ n, CommRing (R n)] where
  π : ∀ n, R (n + 1) → R n
  π_one : ∀ n, π n 1 = 1
  π_add : ∀ n a b, π n (a + b) = π n a + π n b
  π_mul : ∀ n a b, π n (a * b) = π n a * π n b

/-- Surjectivity of all transition maps in an inverse system of rings. -/
def AllSurj {R : Nat → Type} [∀ n, CommRing (R n)] (S : InvRingSys R) : Prop :=
  ∀ n (a : R n), ∃ b : R (n + 1), S.π n b = a

/-- Elements of the inverse limit ring `A = lim_n R_n`. -/
structure InvLim {R : Nat → Type} [∀ n, CommRing (R n)] (S : InvRingSys R) where
  val : ∀ n, R n
  compat : ∀ n, S.π n (val (n + 1)) = val n

/-- Projection `p_n : lim_n R_n → R_n`. -/
def proj {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (n : Nat) (x : InvLim S) : R n :=
  x.val n

/-- Ring operations on `InvLim S`. -/
def invLimZero {R : Nat → Type} [∀ n, CommRing (R n)] (S : InvRingSys R) : InvLim S where
  val _ := 0
  compat n := by
    have h := S.π_add n 0 0
    rw [add_zero] at h
    have := congrArg (· + -S.π n 0) h
    simp only [add_assoc, add_neg_cancel, add_zero] at this
    exact this.symm

def invLimOne {R : Nat → Type} [∀ n, CommRing (R n)] (S : InvRingSys R) : InvLim S where
  val _ := 1
  compat n := S.π_one n

def invLimAdd {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (x y : InvLim S) : InvLim S where
  val n := x.val n + y.val n
  compat n := by rw [S.π_add, x.compat, y.compat]

def invLimNeg {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (x : InvLim S) : InvLim S where
  val n := -x.val n
  compat n := by
    have h := S.π_add n (-x.val (n + 1)) (x.val (n + 1))
    rw [neg_add_cancel, x.compat] at h
    have hz : S.π n 0 = 0 := (invLimZero S).compat n
    rw [hz] at h
    exact eq_neg_of_add_eq_zero_left h.symm

def invLimSub {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (x y : InvLim S) : InvLim S :=
  invLimAdd x (invLimNeg y)

def invLimMul {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (x y : InvLim S) : InvLim S where
  val n := x.val n * y.val n
  compat n := by rw [S.π_mul, x.compat, y.compat]

/-- Natural power `x^k` in `InvLim S`. -/
def invLimPow {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (x : InvLim S) : Nat → InvLim S
  | 0 => invLimOne S
  | k + 1 => invLimMul (invLimPow x k) x

/-- Finite sum in `InvLim S`. -/
def invLimSum {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R} :
    (r : Nat) → (Fin r → InvLim S) → InvLim S
  | 0, _ => invLimZero S
  | r + 1, f => invLimAdd (f ⟨0, Nat.zero_lt_succ r⟩) (invLimSum r (fun i => f i.succ))

/-- Kernel ideal `J_n = ker(p_n : A → R_n)`. -/
def InKer {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (n : Nat) (x : InvLim S) : Prop :=
  proj n x = 0

/-- Part 2 (Surjectivity of projections, separatedness, and completeness of `A = lim_n A_n`):
For any inverse system of commutative rings with surjective transitions:
(a) Every projection `p_n : A → A_n` is surjective (giving `A / J_n ≅ A_n`).
(b) `A` is separated: `⋂_n J_n = {0}`.
(c) `A` is complete: every Cauchy sequence `(y_n)` with `y_{n+1} - y_n ∈ J_n` converges to a
    unique limit `y ∈ A` with `y - y_n ∈ J_n` for all `n`. -/
def Part2 : Prop :=
  ∀ (R : Nat → Type) [∀ n, CommRing (R n)] (S : InvRingSys R), AllSurj S →
    (∀ n (a : R n), ∃ x : InvLim S, proj n x = a) ∧
    (∀ x : InvLim S, (∀ n, InKer n x) → x = invLimZero S) ∧
    (∀ (y : Nat → InvLim S), (∀ n, InKer n (invLimSub (y (n + 1)) (y n))) →
      ∃! lim : InvLim S, ∀ n, InKer n (invLimSub lim (y n)))

/-- Graded-multiplicative kernel condition: `J_0 * J_m ⊆ J_{m+1}` (standard for
`O_X / I^{n+1}`, where `I · I^{m+1} = I^{m+2}`). -/
def GradedKerMul {R : Nat → Type} [∀ n, CommRing (R n)] (S : InvRingSys R) : Prop :=
  ∀ m (a b : InvLim S), InKer 0 a → InKer m b → InKer (m + 1) (invLimMul a b)

/-- Stepwise finite generation of `J_n` by `g : Fin r → InvLim S` modulo higher kernels:
every element of `J_{n+m}` is congruent modulo `J_{n+m+1}` to a linear combination of `g`
with coefficients in `A` (for `m = 0`) or in `J_{m-1}` (for `m ≥ 1`). -/
def StepwiseGen {R : Nat → Type} [∀ n, CommRing (R n)] {S : InvRingSys R}
    (n r : Nat) (g : Fin r → InvLim S) : Prop :=
  (∀ i, InKer n (g i)) ∧
  (∀ x, InKer n x →
    ∃ d : Fin r → InvLim S, InKer (n + 1) (invLimSub x (invLimSum r (fun i => invLimMul (d i) (g i))))) ∧
  (∀ m x, InKer (n + m + 1) x →
    ∃ d : Fin r → InvLim S,
      (∀ i, InKer m (d i)) ∧
      InKer (n + m + 2) (invLimSub x (invLimSum r (fun i => invLimMul (d i) (g i)))))

/-- Part 3 (Adic ideal of definition under finite-type / locally Noetherian or Cartier hypotheses):
(a) Under `GradedKerMul`, `J_0^{k+1} ⊆ J_k` for all `k` (in particular `t ∈ J_0 → t^{n+1} ∈ J_n`).
(b) Finite-type generation (locally Noetherian case): if `g : Fin r → A` stepwise-generates `J_n`,
    then every `x ∈ J_n` is an exact `A`-linear combination `x = ∑_i c_i g_i`.
(c) Effective Cartier divisor case (`r = 1`, `g_0 = t^{n+1}`): if `t ∈ J_0` stepwise-generates
    `J_n` via `t^{n+1}`, then `J_n = (t^{n+1})` as ideals of `A`. -/
def Part3 : Prop :=
  ∀ (R : Nat → Type) [∀ n, CommRing (R n)] (S : InvRingSys R),
    (GradedKerMul S → ∀ k (t : InvLim S), InKer 0 t → InKer k (invLimPow t (k + 1))) ∧
    (∀ n r (g : Fin r → InvLim S), StepwiseGen n r g →
      ∀ x : InvLim S, InKer n x →
        ∃ c : Fin r → InvLim S, x = invLimSum r (fun i => invLimMul (c i) (g i))) ∧
    (GradedKerMul S → ∀ n (t : InvLim S), InKer 0 t →
      (∀ x, InKer n x → ∃ d, InKer (n + 1) (invLimSub x (invLimMul d (invLimPow t (n + 1))))) →
      (∀ m x, InKer (n + m + 1) x →
        ∃ d, InKer m d ∧ InKer (n + m + 2) (invLimSub x (invLimMul d (invLimPow t (n + 1))))) →
      ∀ x : InvLim S, InKer n x ↔ ∃ c : InvLim S, x = invLimMul c (invLimPow t (n + 1)))

/-- Square-zero transition kernels (`ker(π_n)^2 = 0`, automatic for `O_X/I^{n+2} → O_X/I^{n+1}`
since `(I^{n+1})^2 = I^{2n+2} ⊆ I^{n+2}`). -/
def SquareZeroKernels {R : Nat → Type} [∀ n, CommRing (R n)] (S : InvRingSys R) : Prop :=
  ∀ n (a b : R (n + 1)), S.π n a = 0 → S.π n b = 0 → a * b = 0

/-- Part 4 (Hensel-Newton unit lifting for formal completion):
When transitions are surjective with square-zero kernels, an element `u ∈ A = lim_n A_n`
is a unit in `A` if and only if its reduction `p_0(u)` is a unit in `A_0 = Γ(Z, O_Z)`. -/
def Part4 : Prop :=
  ∀ (R : Nat → Type) [∀ n, CommRing (R n)] (S : InvRingSys R),
    AllSurj S → SquareZeroKernels S →
    ∀ u : InvLim S,
      (∃ v : InvLim S, invLimMul u v = invLimOne S) ↔
      (∃ v₀ : R 0, proj 0 u * v₀ = 1)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_504538
