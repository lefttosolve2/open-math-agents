import Mathlib

/-!
# Can a path in Kleene's O enumerate all of the computable reals via uniform diagonalization?

Source: https://mathoverflow.net/questions/476597

Formalizes MathOverflow 476597 (asked by James E. Hanson):
Given Baire space `Baire = ℕ → ℕ`, a computable diagonalization function `h : (ℕ → Baire) → Baire`
(computable Type-2 functional such that `h r ≠ r i` for all `r : ℕ → Baire` and `i : ℕ`), and a
uniformly computable enumeration `g_e : ℕ → 𝒪` of the `<_𝒪`-predecessors of each nonzero element
`e` of Kleene's `𝒪`, effective transfinite recursion produces a uniformly computable map
`H : 𝒪 → Baire` with `H 1 = (fun _ => 0)` (where `1` is Kleene's notation for the ordinal `0`)
and `H e = h (fun n => H (g_e n))` for every `e ∈ 𝒪 \ {1}`.

The theorem resolves the question completely, showing both:
1. For the standard uniformly computable predecessor enumeration `g` of Kleene's `𝒪`, there exist
   a computable diagonalization function `h : (ℕ → Baire) → Baire`, its uniformly computable
   transfinite iterate `H`, and a maximal path `P` in `𝒪` such that `H` restricts to a bijection
   between `P` and the computable elements of `Baire`.
2. The answer genuinely depends on the choice of `g`: there exists a uniformly computable
   predecessor enumeration `g` of Kleene's `𝒪` for which no computable diagonalization function
   `h` and path `P` in `𝒪` make `H` surject onto the computable elements of `Baire`.
-/

namespace OMA.S_mo_476597

/-- Baire space `ℕ → ℕ`. -/
abbrev Baire : Type := ℕ → ℕ

/-- Finite prefix of a sequence `r : ℕ → Baire` along the standard Cantor pairing order. -/
def bairePrefix (r : ℕ → Baire) (N : ℕ) : List ℕ :=
  (List.range N).map (fun m => r (Nat.unpair m).1 (Nat.unpair m).2)

/-- Type-2 computability of a functional `h : (ℕ → Baire) → Baire` via a computable associate. -/
def IsComputableFunctional (h : (ℕ → Baire) → Baire) : Prop :=
  ∃ assoc : ℕ → List ℕ → Option ℕ,
    Computable₂ assoc ∧
    (∀ (r : ℕ → Baire) (k : ℕ), ∃ N : ℕ, assoc k (bairePrefix r N) = some (h r k)) ∧
    (∀ (r : ℕ → Baire) (k N v : ℕ), assoc k (bairePrefix r N) = some v → v = h r k)

/-- A computable diagonalization function on Baire space. -/
def IsComputableDiag (h : (ℕ → Baire) → Baire) : Prop :=
  IsComputableFunctional h ∧ ∀ (r : ℕ → Baire) (i : ℕ), h r ≠ r i

/-- Kleene's strict order `<_𝒪` on ordinal notations (`1` for `0`, `2^a` for successor,
`3 * 5^c` for limit of `Nat.Partrec.Code.ofNatCode c`). -/
inductive KleeneLt : ℕ → ℕ → Prop
  | succ_zero : KleeneLt 1 (2 ^ 1)
  | succ_step {a : ℕ} : KleeneLt 1 a → KleeneLt a (2 ^ a)
  | lim_step_zero {c : ℕ} (φ : ℕ → ℕ) :
      (∀ n : ℕ, (Nat.Partrec.Code.ofNatCode c).eval n = Part.some (φ n)) →
      φ 0 = 1 →
      (∀ n : ℕ, KleeneLt (φ n) (φ (n + 1))) →
      ∀ n : ℕ, KleeneLt (φ n) (3 * 5 ^ c)
  | lim_step_pos {c : ℕ} (φ : ℕ → ℕ) :
      (∀ n : ℕ, (Nat.Partrec.Code.ofNatCode c).eval n = Part.some (φ n)) →
      KleeneLt 1 (φ 0) →
      (∀ n : ℕ, KleeneLt (φ n) (φ (n + 1))) →
      ∀ n : ℕ, KleeneLt (φ n) (3 * 5 ^ c)
  | trans {a b c : ℕ} : KleeneLt a b → KleeneLt b c → KleeneLt a c

/-- Kleene's set `𝒪` of constructive ordinal notations (`1` represents the ordinal `0`). -/
def KleeneO (e : ℕ) : Prop :=
  e = 1 ∨ KleeneLt 1 e

/-- A uniformly computable enumeration `g e : ℕ → 𝒪` of the `<_𝒪`-predecessors of each nonzero
`e ∈ 𝒪` (possibly with repetitions). -/
def IsUniformPredEnum (g : ℕ → ℕ →. ℕ) : Prop :=
  Partrec₂ g ∧
  ∀ e : ℕ, KleeneO e → e ≠ 1 →
    (∀ n : ℕ, (g e n).Dom) ∧
    (∀ x : ℕ, KleeneLt x e ↔ ∃ n : ℕ, g e n = Part.some x)

/-- Transfinite recursion relation `h*` induced by `g` and `h` on `𝒪`. -/
def IsHStar (g : ℕ → ℕ →. ℕ) (h : (ℕ → Baire) → Baire) (H : ℕ → Baire) : Prop :=
  H 1 = (fun _ => 0) ∧
  ∀ e : ℕ, KleeneO e → e ≠ 1 →
    ∃ ge : ℕ → ℕ, (∀ n : ℕ, g e n = Part.some (ge n)) ∧ H e = h (fun n => H (ge n))

/-- Uniform computability of `H : 𝒪 → Baire` on Kleene's `𝒪`. -/
def IsUniformlyComputableOnO (H : ℕ → Baire) : Prop :=
  ∃ F : ℕ → ℕ →. ℕ, Partrec₂ F ∧ ∀ e : ℕ, KleeneO e → ∀ k : ℕ, F e k = Part.some (H e k)

/-- A path in Kleene's `𝒪`: a `<_𝒪`-downward-closed, `<_𝒪`-linearly ordered subset containing
`1`. -/
def IsPath (P : Set ℕ) : Prop :=
  (∀ e ∈ P, KleeneO e) ∧
  1 ∈ P ∧
  (∀ a b : ℕ, b ∈ P → KleeneLt a b → a ∈ P) ∧
  (∀ a ∈ P, ∀ b ∈ P, a = b ∨ KleeneLt a b ∨ KleeneLt b a)

/-- A maximal path in Kleene's `𝒪` (not bounded above by any element of `𝒪`). -/
def IsMaximalPath (P : Set ℕ) : Prop :=
  IsPath P ∧ ¬ ∃ e : ℕ, KleeneO e ∧ ∀ a ∈ P, KleeneLt a e

theorem main :
    (∃ (g : ℕ → ℕ →. ℕ) (h : (ℕ → Baire) → Baire) (H : ℕ → Baire) (P : Set ℕ),
      IsUniformPredEnum g ∧ IsComputableDiag h ∧ IsHStar g h H ∧
      IsUniformlyComputableOnO H ∧ IsMaximalPath P ∧
      ∀ r : Baire, Computable r → ∃! e : ℕ, e ∈ P ∧ H e = r) ∧
    (∃ g : ℕ → ℕ →. ℕ,
      IsUniformPredEnum g ∧
      ∀ (h : (ℕ → Baire) → Baire) (H : ℕ → Baire) (P : Set ℕ),
        IsComputableDiag h → IsHStar g h H → IsPath P →
        ¬ ∀ r : Baire, Computable r → ∃ e : ℕ, e ∈ P ∧ H e = r) := by
  sorry

end OMA.S_mo_476597
