import OMAStatements.S_mo_392387

import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory

namespace AckermannCells

/-- The three transitions of the stack evaluator. -/
abbrev Config := List ℕ × ℕ

inductive Step : Config → Config → Prop where
  | inc (s : List ℕ) (x : ℕ) : Step (0 :: s, x) (s, x + 1)
  | reset (m : ℕ) (s : List ℕ) : Step ((m + 1) :: s, 0) (m :: s, 1)
  | expand (m x : ℕ) (s : List ℕ) :
      Step ((m + 1) :: s, x + 1) ((m + 1) :: m :: s, x)

def start (n : ℕ) : Config := (List.replicate n 0 ++ [n], 0)

def Cell (n : ℕ) := {k : ℕ // 0 < k ∧
  ∃ s : List ℕ, Relation.ReflTransGen Step (start n) (s, k)}

abbrev Obj := Discrete ((n : ℕ) × Cell n)


abbrev Reach := Relation.ReflTransGen Step

def value : List ℕ → ℕ → ℕ
  | [], x => x
  | m :: s, x => value s (ack m x)

theorem preserves {p q : Config} (h : Step p q) :
    value p.1 p.2 = value q.1 q.2 := by
  cases h <;> simp [value]

theorem invariant {p q : Config} (h : Reach p q) :
    value p.1 p.2 = value q.1 q.2 := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (preserves step)

theorem lower (s : List ℕ) (x : ℕ) : x ≤ value s x := by
  induction s generalizing x with
  | nil => exact le_rfl
  | cons m s ih => exact (lt_ack_right m x).le.trans (ih (ack m x))

theorem frame (m x : ℕ) (s : List ℕ) : Reach (m :: s, x) (s, ack m x) := by
  induction m generalizing x s with
  | zero => simpa only [ack_zero] using Relation.ReflTransGen.single (Step.inc s x)
  | succ m outer =>
    induction x generalizing s with
    | zero => simpa only [ack_succ_zero] using (Relation.ReflTransGen.single (Step.reset m s)).trans (outer 1 s)
    | succ x inner =>
      rw [ack_succ_succ]
      exact ((Relation.ReflTransGen.single (Step.expand m x s)).trans
        (inner (m :: s))).trans (outer (ack (m + 1) x) s)

theorem finish (s : List ℕ) (x : ℕ) : Reach (s, x) ([], value s x) := by
  induction s generalizing x with
  | nil => exact .refl
  | cons m s ih => exact (frame m x s).trans (ih (ack m x))

theorem prefixValue (k : ℕ) (s : List ℕ) (x : ℕ) :
    value (List.replicate k 0 ++ s) x = value s (x + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, value, ack_zero, ih]
    congr 1; omega

theorem unitRise {p q : Config} (h : Step p q) : q.2 ≤ p.2 + 1 := by
  cases h <;> dsimp <;> omega

theorem intermediate {p q : Config} (run : Reach p q) (k : ℕ)
    (lo : p.2 ≤ k) (hi : k ≤ q.2) : ∃ s, Reach p (s, k) := by
  induction run with
  | refl =>
    obtain rfl : k = p.2 := le_antisymm hi lo
    exact ⟨p.1, .refl⟩
  | @tail a b before last ih =>
    by_cases h : k ≤ a.2
    · exact ih h
    · have rise := unitRise last
      obtain rfl : k = b.2 := by omega
      exact ⟨b.1, before.tail last⟩

theorem seen_iff (n k : ℕ) :
    (∃ s, Reach (start n) (s, k)) ↔ k ≤ ack n n := by
  have initial : value (start n).1 (start n).2 = ack n n := by simp [start, prefixValue, value]
  constructor
  · rintro ⟨s, path⟩
    exact (lower s k).trans ((invariant path).symm.trans initial).le
  · intro hk
    apply intermediate (finish (start n).1 (start n).2) k (Nat.zero_le k)
    exact initial.symm ▸ hk

def cellsEquiv (n : ℕ) : Cell n ≃ Fin (ack n n) where
  toFun c := ⟨c.val - 1, by
    have h := (seen_iff n c.val).mp c.property.2
    have hp := c.property.1
    omega⟩
  invFun i := ⟨i.val + 1, Nat.zero_lt_succ _, (seen_iff n _).mpr i.isLt⟩
  left_inv c := Subtype.ext (by have := c.property.1; dsimp; omega)
  right_inv i := Fin.ext (by simp)

end AckermannCells

open AckermannCells

theorem OMA.solution : type_of% @OMA.S_mo_392387.main := by
  let F : Obj ⥤ FintypeCat.{0} := Discrete.functor
    (fun x : (n : ℕ) × Cell n => FintypeCat.of (Fin x.1))
  refine ⟨Obj, inferInstance, F, ⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩, ?_⟩
  intro n _
  let rep (i : Fin (ack n n)) : Obj := Discrete.mk ⟨n, (cellsEquiv n).symm i⟩
  refine ⟨rep, fun i => Nat.card_fin n, ?_⟩
  rintro ⟨⟨m, c⟩⟩ h
  change Nat.card (Fin m) = n at h
  rw [Nat.card_fin] at h
  subst m
  refine ⟨cellsEquiv n c, ?_, ?_⟩
  · apply Nonempty.intro
    apply eqToIso
    simp [rep]
  · intro i hi
    have eq := Discrete.eq_of_hom hi.some.hom
    change (⟨n, c⟩ : (k : ℕ) × Cell k) = ⟨n, (cellsEquiv n).symm i⟩ at eq
    have hc : c = (cellsEquiv n).symm i := by simpa using eq
    rw [hc, Equiv.apply_symm_apply]
