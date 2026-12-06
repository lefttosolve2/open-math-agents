import OMAStatements.S_arxiv_2008_02761
import Mathlib

open OMA.S_arxiv_2008_02761

private lemma fibreMass_nonneg {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (y : Y) :
    0 ≤ fibreMass π w y :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hw x; exact le_rfl]

private lemma sum_fibreMass {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) :
    ∑ y, fibreMass π w y = ∑ x, w x := by
  simp only [fibreMass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma projectedTail_eq_chainTail {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (K : X → X → ℝ) (Q : Y → Y → ℝ)
    (hQ : ∀ x y, Q (π x) y = fibreMass π (K x) y) :
    ∀ (ys : List Y) (x : X), projectedTail π K x ys = chainTail Q (π x) ys
  | [], _ => rfl
  | y :: ys, x => by
    simp only [projectedTail, chainTail, hQ x y]
    simp only [fibreMass]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [projectedTail_eq_chainTail π K Q hQ ys z, hz]
    · simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761.main := by
  intro X Y _ _ _ π μ K hsurj hμ0 hμ1 hK0 hK1 hlump
  classical
  let rep (y : Y) : X := (hsurj y).choose
  have hrep (y : Y) : π (rep y) = y := (hsurj y).choose_spec
  let Q : Y → Y → ℝ := fun y z => fibreMass π (K (rep y)) z
  have hQ : ∀ x y, Q (π x) y = fibreMass π (K x) y := by
    intro x y
    exact hlump (rep (π x)) x (hrep (π x)) y
  refine ⟨Q, ?_, ?_, hQ, ?_, ?_, ?_⟩
  · intro y z
    exact fibreMass_nonneg π (K (rep y)) (hK0 (rep y)) z
  · intro y
    rw [sum_fibreMass, hK1 (rep y)]
  · intro y
    exact fibreMass_nonneg π μ hμ0 y
  · rw [sum_fibreMass, hμ1]
  · intro y ys
    simp only [fibreMass]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [projectedTail_eq_chainTail π K Q hQ ys x, hx]
    · simp
