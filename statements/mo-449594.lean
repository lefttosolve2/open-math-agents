import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

namespace OMA.S_mo_449594

/-
Source: https://mathoverflow.net/questions/449594 by mahu.
Access points upward in the two diagrams, with level zero at the top.
Ordinary adjacent interior levels omit the matching-column edge.
The complete adjacent link in A is the one leaving level x.
The collapsed level s in C has complete adjacent links on both sides.
-/

abbrev Point (n : ℕ) := Fin n × Fin 4

abbrev A (n : ℕ) := {p : Point n // (p.1.val = 0 → p.2.val < 2) ∧
  (p.1.val + 1 = n → p.2.val = 0)}

abbrev C (n s : ℕ) := {p : A n // p.val.1.val = s → p.val.2.val = 0}

def access {n : ℕ} (full : ℕ → Prop) (u v : Point n) : Prop :=
  u = v ∨ v.1.val + 1 < u.1.val ∨
  (v.1.val + 1 = u.1.val ∧
    (v.1.val = 0 ∨ u.1.val + 1 = n ∨ full u.1.val ∨ u.2 ≠ v.2))

abbrev aRel {n : ℕ} (x : ℕ) (u v : A n) : Prop :=
  access (· = x) u.val v.val

abbrev cRel {n s : ℕ} (u v : C n s) : Prop :=
  access (fun i => i = s ∨ i = s + 1) u.val.val v.val.val

inductive Formula (Atom : Type) where
  | atom : Atom → Formula Atom
  | all {I : Type} [Fintype I] : (I → Formula Atom) → Formula Atom
  | any {I : Type} [Fintype I] : (I → Formula Atom) → Formula Atom
  | imp : Formula Atom → Formula Atom → Formula Atom

def forces {W : Type} {Atom : Type} (r : W → W → Prop) (V : Atom → W → Prop)
    (u : W) : Formula Atom → Prop
  | .atom i => V i u
  | @Formula.all _ I _ f => ∀ i : I, forces r V u (f i)
  | @Formula.any _ I _ f => ∃ i : I, forces r V u (f i)
  | .imp f g => ∀ v, r u v → forces r V v f → forces r V v g

def Persistent {W : Type} {Atom : Type} (r : W → W → Prop) (V : Atom → W → Prop) : Prop :=
  ∀ i u v, r u v → V i u → V i v

def Valid {W : Type} {Atom : Type} (r : W → W → Prop) (f : Formula Atom) : Prop :=
  ∀ V, Persistent r V → ∀ u, forces r V u f

/-- An immediate strict successor in the accessibility order. -/
def Covers {W : Type} (r : W → W → Prop) (u v : W) : Prop :=
  r u v ∧ u ≠ v ∧ ∀ z, r u z → r z v → z = u ∨ z = v

abbrev Prefix (n : ℕ) (_h : 5 ≤ n) :=
  {p : C n (n - 2) // p.val.val.1.val < n - 3 ∨
    (p.val.val.1.val = n - 3 ∧ p.val.val.2.val = 0)}

abbrev prefixRel {n : ℕ} {h : 5 ≤ n} (u v : Prefix n h) : Prop :=
  cRel u.val v.val

/-
The counterexample has a fixed variable bound and works for arbitrarily
large n. For the replacement, depth is the level plus one, as in the
diagrams. It is a generated subframe of C_n(n-2), of height n-2.
-/
theorem main : (∀ n : ℕ, 5 ≤ n → ∃ f : Formula (Fin 3 × Fin 4),
    (∀ s : ℕ, 1 ≤ s → s ≤ n - 2 → Valid (@cRel n s) f) ∧
      (∀ x : ℕ, 2 ≤ x → x ≤ n - 2 → ¬ Valid (@aRel n x) f)) ∧
    (∀ (n : ℕ) (h : 5 ≤ n),
      (∀ u : Prefix n h,
        (u.val.val.val.1.val = 1 →
          Nonempty ({v // Covers prefixRel u v} ≃ Fin 2)) ∧
        (2 ≤ u.val.val.val.1.val →
          Nonempty (Fin 3 ↪ {v // Covers prefixRel u v}))) ∧
        (∀ (m : ℕ) (f : Formula (Fin m)),
          Valid (@cRel n (n - 2)) f → Valid (@prefixRel n h) f)) := by sorry

end OMA.S_mo_449594
