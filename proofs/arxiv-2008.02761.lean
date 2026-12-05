import OMAStatements.S_arxiv_2008_02761
import Mathlib

open OMA.S_arxiv_2008_02761

theorem OMA.fm_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) : ∑ y, fibreMass π w y = ∑ x, w x := by
  unfold fibreMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp

theorem OMA.fm_nonneg {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) (h : ∀ x, 0 ≤ w x) (y : Y) : 0 ≤ fibreMass π w y := by
  unfold fibreMass
  refine Finset.sum_nonneg (fun x _ => ?_)
  split_ifs
  · exact h x
  · exact le_refl 0

theorem OMA.fm_const {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (w : X → ℝ) (f : Y → ℝ) (y : Y) :
    fibreMass π (fun x => w x * f (π x)) y = fibreMass π w y * f y := by
  unfold fibreMass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with h
  · show w x * f (π x) = _
    rw [h]
  · simp

theorem OMA.tail_eq {X Y : Type*} [Fintype X] [DecidableEq Y]
    (π : X → Y) (K : X → X → ℝ) (Q : Y → Y → ℝ)
    (hQ : ∀ x y, Q (π x) y = fibreMass π (K x) y) :
    ∀ (ys : List Y) (x : X), projectedTail π K x ys = chainTail Q (π x) ys := by
  intro ys
  induction ys with
  | nil => intro x; simp [projectedTail, chainTail]
  | cons z zs ih =>
    intro x
    simp only [projectedTail, chainTail]
    simp only [ih]
    rw [OMA.fm_const π (K x) (fun y => chainTail Q y zs) z, hQ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_02761.main := by
  intro X Y _ _ _ π μ K hsurj hμ0 hμ1 hK0 hK1 hlump
  choose s hs using hsurj
  have hQ : ∀ x y, fibreMass π (K (s (π x))) y = fibreMass π (K x) y :=
    fun x y => hlump _ _ (hs (π x)) y
  refine ⟨fun y z => fibreMass π (K (s y)) z, ?_, ?_, hQ, ?_, ?_, ?_⟩
  · intro y z; exact OMA.fm_nonneg π _ (hK0 _) z
  · intro y; rw [OMA.fm_sum]; exact hK1 _
  · intro y; exact OMA.fm_nonneg π _ hμ0 y
  · rw [OMA.fm_sum]; exact hμ1
  · intro y ys
    have := OMA.tail_eq π K (fun y z => fibreMass π (K (s y)) z) hQ ys
    simp only [this]
    exact OMA.fm_const π μ (fun y => chainTail (fun y z => fibreMass π (K (s y)) z) y ys) y
