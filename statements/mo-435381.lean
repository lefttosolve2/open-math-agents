import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.UpperLower.Basic

/-!
# Is this equivalent to (some version of) Hechler forcing?

Source: https://mathoverflow.net/questions/435381

Let `ω^{<ω}` be the set of finite strings of natural numbers and `ω^{<ω}_{≠ ∅}` the set of
nonempty finite strings of natural numbers. Noah Schweber defines the forcing notion `ℙ` whose
conditions are pairs `(p, Σ)` with `p : ω^{<ω}_{≠ ∅} ⇀ ω^{<ω}_{≠ ∅}` a finite partial map and
`Σ : ω^{<ω}_{≠ ∅} → ω^{<ω}_{≠ ∅}` a total map extending `p`, ordered by `(p, Σ) ≤ (q, Π)` iff
`p ⊇ q` and for every `σ ∈ ω^{<ω}_{≠ ∅}` there exist (possibly empty) `η, θ ∈ ω^{<ω}` such that
`Σ(σ) = η Π(σ η) θ`.

The question asks whether `ℙ` is forcing-equivalent to Hechler forcing (whose conditions are pairs
`(p, F)` with `p ∈ ω^{<ω}` and `F ∈ ω^ω` extending `p`, ordered by `(p, F) ≤ (q, G)` iff `p ⊇ q`
and `∀ x, F(x) ≥ G(x)`), formalized via order isomorphism of their regular-open Boolean completions
`RO(ℙ)` and `RO(𝔻)`.
-/

namespace OMA.S_mo_435381

/-- Nonempty finite strings of natural numbers `ω^{<ω}_{≠ ∅}`. -/
abbrev NonemptyString : Type :=
  { s : List ℕ // s ≠ [] }

/-- Right-concatenation `σ η ∈ ω^{<ω}_{≠ ∅}` of `σ ∈ ω^{<ω}_{≠ ∅}` with `η ∈ ω^{<ω}`. -/
def appendNoise (σ : NonemptyString) (η : List ℕ) : NonemptyString :=
  ⟨σ.1 ++ η, List.append_ne_nil_of_left_ne_nil σ.2 η⟩

/-- A condition `(p, Σ)` in Schweber's forcing notion `ℙ`: a finite partial map
`p : ω^{<ω}_{≠ ∅} ⇀ ω^{<ω}_{≠ ∅}` together with a total map
`Σ : ω^{<ω}_{≠ ∅} → ω^{<ω}_{≠ ∅}` extending `p`. -/
structure SchweberForcing where
  stem : NonemptyString → Option NonemptyString
  finite_dom : { σ : NonemptyString | stem σ ≠ none }.Finite
  strat : NonemptyString → NonemptyString
  stem_sub : ∀ σ τ : NonemptyString, stem σ = some τ → strat σ = τ

/-- The forcing preorder on `ℙ`: `(p, Σ) ≤ (q, Π)` iff `p ⊇ q` and for every
`σ ∈ ω^{<ω}_{≠ ∅}` there exist `η, θ ∈ ω^{<ω}` with `Σ(σ) = η Π(σ η) θ`. -/
instance instPreorderSchweberForcing : Preorder SchweberForcing where
  le c d :=
    (∀ σ τ : NonemptyString, d.stem σ = some τ → c.stem σ = some τ) ∧
      ∀ σ : NonemptyString, ∃ η θ : List ℕ,
        (c.strat σ).1 = η ++ (d.strat (appendNoise σ η)).1 ++ θ
  le_refl c :=
    ⟨fun _ _ h => h, fun σ =>
      ⟨[], [],
        have hnil : appendNoise σ [] = σ := Subtype.ext (List.append_nil σ.1)
        Eq.symm
          ((List.append_nil _).trans
            ((List.nil_append _).trans (congrArg Subtype.val (congrArg c.strat hnil))))⟩⟩
  le_trans a b c hab hbc :=
    ⟨fun σ τ h => hab.1 σ τ (hbc.1 σ τ h), fun σ =>
      Exists.elim (hab.2 σ) fun η₁ h₁ =>
        Exists.elim h₁ fun θ₁ h₁eq =>
          Exists.elim (hbc.2 (appendNoise σ η₁)) fun η₂ h₂ =>
            Exists.elim h₂ fun θ₂ h₂eq =>
              ⟨η₁ ++ η₂, θ₂ ++ θ₁,
                let m := (c.strat (appendNoise (appendNoise σ η₁) η₂)).1
                let m' := (c.strat (appendNoise σ (η₁ ++ η₂))).1
                have happ : appendNoise (appendNoise σ η₁) η₂ = appendNoise σ (η₁ ++ η₂) :=
                  Subtype.ext (List.append_assoc σ.1 η₁ η₂)
                have hm : m = m' := congrArg Subtype.val (congrArg c.strat happ)
                calc (a.strat σ).1
                    = η₁ ++ (b.strat (appendNoise σ η₁)).1 ++ θ₁ := h₁eq
                  _ = η₁ ++ (η₂ ++ m ++ θ₂) ++ θ₁ :=
                        congrArg (fun x => η₁ ++ x ++ θ₁) h₂eq
                  _ = η₁ ++ (η₂ ++ m' ++ θ₂) ++ θ₁ :=
                        congrArg (fun x => η₁ ++ (η₂ ++ x ++ θ₂) ++ θ₁) hm
                  _ = η₁ ++ (η₂ ++ (m' ++ θ₂)) ++ θ₁ :=
                        congrArg (fun x => η₁ ++ x ++ θ₁) (List.append_assoc η₂ m' θ₂)
                  _ = (η₁ ++ η₂ ++ (m' ++ θ₂)) ++ θ₁ :=
                        congrArg (fun x => x ++ θ₁)
                          (Eq.symm (List.append_assoc η₁ η₂ (m' ++ θ₂)))
                  _ = (η₁ ++ η₂) ++ ((m' ++ θ₂) ++ θ₁) :=
                        List.append_assoc (η₁ ++ η₂) (m' ++ θ₂) θ₁
                  _ = (η₁ ++ η₂) ++ (m' ++ (θ₂ ++ θ₁)) :=
                        congrArg (fun x => (η₁ ++ η₂) ++ x) (List.append_assoc m' θ₂ θ₁)
                  _ = (η₁ ++ η₂) ++ m' ++ (θ₂ ++ θ₁) :=
                        Eq.symm (List.append_assoc (η₁ ++ η₂) m' (θ₂ ++ θ₁))⟩⟩

/-- A condition `(p, F)` in Hechler forcing: a finite string `p ∈ ω^{<ω}` and a total function
`F ∈ ω^ω` extending `p`. -/
structure HechlerForcing where
  stem : List ℕ
  func : ℕ → ℕ
  stem_sub : ∀ (i : ℕ) (hi : i < stem.length), func i = stem[i]

/-- The forcing preorder on Hechler forcing: `(p, F) ≤ (q, G)` iff `p ⊇ q` and
`∀ x, F(x) ≥ G(x)`. -/
instance instPreorderHechlerForcing : Preorder HechlerForcing where
  le c d := d.stem <+: c.stem ∧ ∀ x : ℕ, d.func x ≤ c.func x
  le_refl c := ⟨List.prefix_refl c.stem, fun x => Nat.le_refl (c.func x)⟩
  le_trans a b c hab hbc :=
    ⟨hbc.1.trans hab.1, fun x => Nat.le_trans (hbc.2 x) (hab.2 x)⟩

/-- A subset `U` of a forcing preorder `P` is regular open in the forcing topology if `U` is
downward-closed and contains every condition below which `U` is dense. -/
def IsForcingRegularOpen (P : Type*) [Preorder P] (U : Set P) : Prop :=
  IsLowerSet U ∧ ∀ p : P, (∀ q ≤ p, ∃ r ≤ q, r ∈ U) → p ∈ U

/-- The regular-open Boolean completion `RO(P)` of a forcing preorder `P`, ordered by subset
inclusion. -/
abbrev BooleanCompletion (P : Type*) [Preorder P] : Type _ :=
  { U : Set P // IsForcingRegularOpen P U }

/-- Two forcing preorders `P` and `Q` are forcing-equivalent if their Boolean completions
`RO(P)` and `RO(Q)` are order-isomorphic (equivalently, isomorphic as complete Boolean
algebras). -/
def ForcingEquivalent (P Q : Type*) [Preorder P] [Preorder Q] : Prop :=
  Nonempty (BooleanCompletion P ≃o BooleanCompletion Q)

theorem main : ForcingEquivalent SchweberForcing HechlerForcing := by
  sorry

end OMA.S_mo_435381
